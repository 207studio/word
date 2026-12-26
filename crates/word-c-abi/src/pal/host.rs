#[cfg(test)]
mod tests;
mod wire;

use super::PalSchemaV1 as S;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use wire::{Page, Record};

pub type Result<T> = std::result::Result<T, i64>;

fn require(condition: bool, status: i64) -> Result<()> {
    condition.then_some(()).ok_or(status)
}

pub struct Policy {
    grants: i64,
    pub schema: i64,
    pub fonts: BTreeSet<i64>,
    pub images: BTreeSet<i64>,
    pub capabilities: BTreeMap<i64, i64>,
    pub terminal_capacity: usize,
}

impl Policy {
    pub fn new(schema: i64, deployable: i64, host_grants: i64) -> Self {
        Self {
            schema,
            grants: deployable & host_grants & (S::GRANT_WINDOW * 2 - 1),
            fonts: BTreeSet::new(),
            images: BTreeSet::new(),
            capabilities: BTreeMap::new(),
            terminal_capacity: (S::REQUEST_CAP + S::EVENT_CAP) as usize,
        }
    }

    pub fn grants(&self) -> i64 {
        self.grants
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Request {
    pub op: i64,
    pub id: i64,
    pub cap: i64,
    pub handle: i64,
    pub argument: i64,
    pub payload: Vec<u8>,
}

#[derive(Debug)]
pub struct Accepted {
    pub page: Vec<u8>,
    pub requests: Vec<Request>,
}

#[derive(Clone, Copy)]
struct Job {
    op: i64,
    cap: i64,
    grant: i64,
    argument: i64,
    bytes: i64,
}

#[derive(Clone)]
struct QueuedEvent {
    event: Record,
    payload: Vec<u8>,
}

#[derive(Clone, Default)]
struct Services {
    last_id: i64,
    active: BTreeMap<i64, Job>,
    ready: VecDeque<QueuedEvent>,
    handles: BTreeMap<i64, (i64, i64)>,
}

impl Services {
    fn resolve(&mut self, id: i64, time: i64, status: i64) {
        self.ready.push_back(QueuedEvent {
            event: [S::EVENT_COMPLETION, id, time, status, 0, 0, 0, 0],
            payload: Vec::new(),
        });
    }

    fn authorize(&self, r: &Request, policy: &Policy, grants: i64, gesture: bool) -> Result<i64> {
        let required = match r.op {
            S::OP_ARM | S::OP_CANCEL => S::GRANT_TIMER,
            S::OP_SET_TITLE => S::GRANT_WINDOW,
            S::OP_OPEN_READ | S::OP_READ => S::GRANT_READ,
            S::OP_OPEN_WRITE | S::OP_WRITE => S::GRANT_WRITE,
            S::OP_CONNECT | S::OP_RECEIVE | S::OP_SEND => S::GRANT_NET,
            S::OP_CLIPBOARD_READ | S::OP_CLIPBOARD_WRITE if gesture => S::GRANT_CLIPBOARD,
            S::OP_CLOSE => self.handles.get(&r.handle).ok_or(S::SERVICE_BAD_HANDLE)?.1,
            _ => return Err(S::SERVICE_DENIED),
        };
        let available = if r.cap == 0 {
            grants
        } else {
            grants & policy.capabilities.get(&r.cap).copied().unwrap_or(0)
        };
        require(available & required != 0, S::SERVICE_DENIED)?;
        if r.handle != 0 && r.op != S::OP_SET_TITLE {
            require(
                self.handles.get(&r.handle) == Some(&(r.cap, required)),
                S::SERVICE_BAD_HANDLE,
            )?;
        }
        Ok(required)
    }

    fn submit(
        &mut self,
        page: Page<'_>,
        policy: &Policy,
        requests: Vec<Request>,
    ) -> Result<Vec<Request>> {
        require(
            self.pending() + self.active.len() + requests.len() <= policy.terminal_capacity,
            S::STATUS_CAPACITY,
        )?;
        let time = page.get(S::H_NOW_US);
        let grants = policy.grants & page.get(S::H_GRANTS);
        let gesture = page.events().any(|e| {
            matches!(
                e,
                [S::EVENT_POINTER, _, _, _, _, _, S::POINTER_DOWN, _]
                    | [S::EVENT_KEY, _, _, _, 1, 0, _, _]
            )
        });
        let mut accepted = Vec::with_capacity(requests.len());
        for r in requests {
            require(r.id > self.last_id, S::STATUS_PROTOCOL)?;
            self.last_id = r.id;
            let grant = match self.authorize(&r, policy, grants, gesture) {
                Ok(grant) => grant,
                Err(status) => {
                    self.resolve(r.id, time, status);
                    continue;
                }
            };
            if r.op == S::OP_CANCEL {
                if self
                    .active
                    .get(&r.argument)
                    .is_some_and(|job| job.op == S::OP_ARM)
                {
                    self.active.remove(&r.argument);
                    self.resolve(r.argument, time, S::SERVICE_CANCELLED);
                    self.resolve(r.id, time, S::SERVICE_OK);
                    accepted.push(r);
                } else {
                    self.resolve(r.id, time, S::SERVICE_INVALID);
                }
                continue;
            }
            if r.op == S::OP_CLOSE {
                self.handles.remove(&r.handle);
            } else if self.outstanding() >= S::REQUEST_CAP as usize {
                self.resolve(r.id, time, S::SERVICE_BUSY);
                continue;
            }
            self.active.insert(
                r.id,
                Job {
                    op: r.op,
                    cap: r.cap,
                    grant,
                    argument: r.argument,
                    bytes: r.payload.len() as i64,
                },
            );
            accepted.push(r);
        }
        Ok(accepted)
    }

    fn outstanding(&self) -> usize {
        self.active.values().filter(|j| j.op != S::OP_CLOSE).count()
    }

    fn pending(&self) -> usize {
        self.ready.iter().filter(|item| item.is_terminal()).count()
    }

    fn delivered(&self, input: Page<'_>) -> Result<usize> {
        let mut count = 0;
        for e in input.events() {
            let Some(item) = self.ready.get(count) else {
                require(
                    !matches!(e[0], S::EVENT_COMPLETION | S::EVENT_TIMER),
                    S::STATUS_PROTOCOL,
                )?;
                continue;
            };
            let mut expected = item.event;
            if let Some(slot) = item.offset_slot() {
                expected[slot] = e[slot];
                require(
                    input.input(e[slot], e[slot + 1])? == item.payload,
                    S::STATUS_PROTOCOL,
                )?;
            }
            require(e == expected, S::STATUS_PROTOCOL)?;
            count += 1;
        }
        Ok(count)
    }
}

impl QueuedEvent {
    fn is_terminal(&self) -> bool {
        matches!(self.event[0], S::EVENT_COMPLETION | S::EVENT_TIMER)
    }

    fn offset_slot(&self) -> Option<usize> {
        match self.event[0] {
            S::EVENT_COMPLETION => Some(S::E_C as usize),
            S::EVENT_TEXT => Some(S::E_A as usize),
            _ => None,
        }
    }

    fn replaces(&self, prev: &Self) -> bool {
        match (prev.event, self.event) {
            ([S::EVENT_RESIZE, ..], [S::EVENT_RESIZE, ..]) => true,
            (
                [S::EVENT_POINTER, id, _, _, _, _, S::POINTER_MOVE, _],
                [S::EVENT_POINTER, next, _, _, _, _, S::POINTER_MOVE, _],
            ) => id == next,
            _ => false,
        }
    }
}

#[derive(Default)]
struct Instance {
    seq: i64,
    id: i64,
    platform: i64,
    surface: i64,
    phase: i64,
    now: i64,
    state: Vec<u8>,
}

impl Instance {
    fn check(&self, page: Page<'_>) -> Result<()> {
        let phase = page.get(S::H_PHASE);
        let legal = match (self.seq, self.phase) {
            (0, _) => phase == S::PHASE_INIT,
            (_, S::PHASE_SUSPEND) => matches!(phase, S::PHASE_RESUME | S::PHASE_SHUTDOWN),
            (_, S::PHASE_SHUTDOWN) => false,
            _ => matches!(phase, S::PHASE_FRAME | S::PHASE_SUSPEND | S::PHASE_SHUTDOWN),
        };
        require(
            legal
                && self.seq.checked_add(1) == Some(page.get(S::H_SEQ))
                && page.get(S::H_NOW_US) >= self.now,
            S::STATUS_PROTOCOL,
        )?;
        if self.seq > 0 {
            require(
                page.get(S::H_INSTANCE) == self.id
                    && page.get(S::H_PLATFORM) == self.platform
                    && (page.get(S::H_SURFACE) == self.surface || phase == S::PHASE_RESUME),
                S::STATUS_PROTOCOL,
            )?;
            require(page.state()? == self.state, S::STATUS_STATE)?;
        }
        Ok(())
    }
}

pub struct Host {
    policy: Policy,
    instance: Instance,
    services: Services,
    retry: Option<Vec<u8>>,
}

impl Host {
    pub fn new(policy: Policy) -> Self {
        Self {
            policy,
            instance: Instance::default(),
            services: Services::default(),
            retry: None,
        }
    }

    pub fn outstanding(&self) -> usize {
        self.services.outstanding()
    }

    pub fn pending(&self) -> usize {
        self.services.pending()
    }

    pub fn state(&self) -> &[u8] {
        &self.instance.state
    }

    pub fn reserve_terminals(&mut self, capacity: usize) -> Result<()> {
        if capacity > self.policy.terminal_capacity {
            self.services
                .ready
                .try_reserve(capacity.saturating_sub(self.services.ready.len()))
                .map_err(|_| S::STATUS_CAPACITY)?;
            self.policy.terminal_capacity = capacity;
        }
        Ok(())
    }

    pub fn prepare(&mut self, bytes: &mut [u8]) -> Result<()> {
        let page = Page::parse(bytes)?;
        if let Some(retry) = &self.retry {
            bytes.copy_from_slice(retry);
            return Ok(());
        }
        page.validate(self.policy.schema)?;
        let now = page.get(S::H_NOW_US);
        let mut incoming = Vec::new();
        for event in page.events() {
            let mut item = QueuedEvent {
                event,
                payload: Vec::new(),
            };
            require(!item.is_terminal(), S::STATUS_PROTOCOL)?;
            if let Some(slot) = item.offset_slot() {
                item.payload = page.input(event[slot], event[slot + 1])?.to_vec();
            }
            incoming.push(item);
        }
        if self.instance.seq > 0 {
            let state = self.state();
            put(bytes, S::H_STATE_BYTES, state.len() as i64);
            let start = (S::STATE_BASE * S::WORD_BYTES) as usize;
            bytes[start..start + S::STATE_CAP as usize].fill(0);
            bytes[start..start + state.len()].copy_from_slice(state);
        }
        self.instance.check(Page::parse(bytes)?)?;
        let queue = &mut self.services.ready;
        for item in incoming {
            if queue.back().is_some_and(|last| item.replaces(last)) {
                queue.pop_back();
            }
            queue.push_back(item);
        }
        bytes[(S::EVENT_BASE * S::WORD_BYTES) as usize..(S::STATE_BASE * S::WORD_BYTES) as usize]
            .fill(0);
        let mut used = 0;
        let mut count = 0;
        for item in queue.iter().take(S::EVENT_CAP as usize) {
            let len = item.payload.len() as i64;
            if len > S::INPUT_CAP - used || item.event[S::E_TIME_US as usize] > now {
                break;
            }
            let mut event = item.event;
            if let Some(slot) = item.offset_slot() {
                event[slot] = used;
                let start = (S::INPUT_BASE * S::WORD_BYTES + used) as usize;
                bytes[start..start + len as usize].copy_from_slice(&item.payload);
                used += len;
            }
            for (i, value) in event.into_iter().enumerate() {
                put(
                    bytes,
                    S::EVENT_BASE + count * S::RECORD_WORDS + i as i64,
                    value,
                );
            }
            count += 1;
        }
        put(bytes, S::H_EVENT_COUNT, count);
        put(bytes, S::H_INPUT_BYTES, used);
        self.retry = Some(bytes.to_vec());
        Ok(())
    }

    pub fn step(&mut self, bytes: &[u8], run: impl FnOnce(&mut [u8]) -> i64) -> Result<Accepted> {
        let input = Page::parse(bytes)?;
        input.validate(self.policy.schema)?;
        self.instance.check(input)?;
        require(
            self.retry.as_deref().is_none_or(|retry| retry == bytes),
            S::STATUS_PROTOCOL,
        )?;
        let delivered = self.services.delivered(input)?;
        self.retry.get_or_insert_with(|| bytes.to_vec());
        let mut output = bytes.to_vec();
        match run(&mut output) {
            S::STATUS_OK => (),
            status @ S::STATUS_ABI..=S::STATUS_STATE => return Err(status),
            _ => return Err(S::STATUS_PROTOCOL),
        }
        let after = Page::parse(&output)?;
        let requests = after.output(input, &self.policy)?;
        let mut next = self.services.clone();
        next.ready.drain(..delivered);
        let accepted = next.submit(input, &self.policy, requests)?;
        let phase = input.get(S::H_PHASE);
        self.instance = Instance {
            seq: input.get(S::H_SEQ),
            id: input.get(S::H_INSTANCE),
            platform: input.get(S::H_PLATFORM),
            surface: input.get(S::H_SURFACE),
            now: input.get(S::H_NOW_US),
            phase,
            state: after.state()?.to_vec(),
        };
        self.services = if phase == S::PHASE_SHUTDOWN {
            Services::default()
        } else {
            next
        };
        self.retry = None;
        Ok(Accepted {
            page: output,
            requests: accepted,
        })
    }

    pub fn fire(&mut self, id: i64, time: i64) -> Result<()> {
        let job = self.services.active.get(&id).ok_or(S::STATUS_PROTOCOL)?;
        require(
            job.op == S::OP_ARM && time >= self.instance.now && time >= job.argument,
            S::STATUS_PROTOCOL,
        )?;
        self.services.ready.push_back(QueuedEvent {
            event: [S::EVENT_TIMER, id, time, 0, job.argument, 0, 0, 0],
            payload: Vec::new(),
        });
        self.services.active.remove(&id);
        Ok(())
    }

    pub fn complete(
        &mut self,
        id: i64,
        time: i64,
        status: i64,
        handle: i64,
        processed: i64,
        payload: &[u8],
    ) -> Result<()> {
        let job = self.services.active.get(&id).ok_or(S::STATUS_PROTOCOL)?;
        require(
            time >= self.instance.now && (S::SERVICE_OK..=S::SERVICE_BUSY).contains(&status),
            S::STATUS_PROTOCOL,
        )?;
        require(
            handle >= 0 && processed >= 0 && payload.len() <= S::INPUT_CAP as usize,
            S::STATUS_RANGE,
        )?;
        let len = payload.len() as i64;
        if status == S::SERVICE_OK {
            match job.op {
                S::OP_OPEN_READ | S::OP_OPEN_WRITE | S::OP_CONNECT => {
                    require(
                        handle > 0
                            && processed == 0
                            && len == 0
                            && !self.services.handles.contains_key(&handle),
                        S::STATUS_PROTOCOL,
                    )?;
                    self.services.handles.insert(handle, (job.cap, job.grant));
                }
                S::OP_READ | S::OP_RECEIVE => require(
                    handle == 0 && processed == len && len <= job.argument,
                    S::STATUS_RANGE,
                )?,
                S::OP_WRITE | S::OP_SEND | S::OP_CLIPBOARD_WRITE => require(
                    handle == 0 && len == 0 && processed <= job.bytes,
                    S::STATUS_RANGE,
                )?,
                S::OP_CLIPBOARD_READ => {
                    wire::utf8(payload)?;
                    require(handle == 0 && processed == len, S::STATUS_RANGE)?;
                }
                S::OP_ARM => return Err(S::STATUS_PROTOCOL),
                _ => require(
                    handle == 0 && processed == 0 && len == 0,
                    S::STATUS_PROTOCOL,
                )?,
            }
        } else {
            require(
                handle == 0 && processed == 0 && len == 0,
                S::STATUS_PROTOCOL,
            )?;
        }
        self.services.active.remove(&id);
        self.services.ready.push_back(QueuedEvent {
            event: [
                S::EVENT_COMPLETION,
                id,
                time,
                status,
                handle,
                processed,
                0,
                len,
            ],
            payload: payload.to_vec(),
        });
        Ok(())
    }
}

fn put(bytes: &mut [u8], slot: i64, value: i64) {
    let offset = (slot * S::WORD_BYTES) as usize;
    bytes[offset..offset + S::WORD_BYTES as usize].copy_from_slice(&value.to_le_bytes());
}
