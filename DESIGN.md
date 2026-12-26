# WORD — 완전히 AI 에이전트를 위해 설계된 증명 기반 시스템 프로그래밍 언어

> **W**itness-**O**riented **R**efined **D**eterministic Language (`WORD v3.0.0-alpha`)
>
> *"안전성 의무와 계약은 컴파일 시점에 증명하고, 증명하지 않는 것은 신뢰 경계로 명시한다."*
>
> 현재 `wordc --version` 출력은 `wordc 3.0.0-alpha (WORD v3.0.0-alpha)`이다. v0.1부터의 설계 기록은 당시 버전 기준이다. 버전별 측정값과 에이전트 감사 기록은 당시의 자체 보고이며 외부 인증이 아니다. 현재의 검증 범위와 신뢰 경계는 `README.md`를 따른다.

---

## 1. 핵심 비전: 왜 Rust도, Blood도 에이전트에게는 충분하지 않은가

기존 프로그래밍 언어는 **인간의 인지 한계**를 중심으로 설계되었다.

- **Rust**는 메모리 안전성을 혁신했지만, 인간을 위한 명시적 라이프타임(`'a`), LLVM 기반의 무거운 컴파일 파이프라인(수 초~수 분), `unsafe` 탈출구, 그리고 논리적 정확성을 담보하기 위한 거대한 `cargo test` 스위트가 에이전트의 고속 편집 루프를 가로막는다.
- **Blood** (Anomaly, 2026)는 `unsafe` 제거, 대수적 이펙트(`needs`), 정제 타입(Refinement Types), 밀리초 단위 함수 캐시 재검증으로 큰 진전을 이루었다. 그러나 Blood는 여전히 **"인간을 위한 언어"**를 표방하며, **테스트 코드의 존재를 전제**(인메모리 핸들러 기반 고속 모킹·결함 주입 테스트)한다. 또한 텍스트 기반 문법, 국소적 경계 검사 위주의 정제 타입, 테스트 오라클 의존 구조는 완전 자율 에이전트 시대의 본질적 병목을 남긴다.

**WORD**는 처음부터 **인간이 아니라 프론티어 AI 에이전트(네온, 아스트라, 미토스, 오푸스)**를 1급 사용자(First-Class Citizen)로 삼아 설계된 차세대 시스템 언어다.

---

## 2. 4대 프론티어 에이전트 모델별 요구사항과 WORD의 해법

각 프론티어 모델은 추론 특성, 컨텍스트 경제학, 실행 수명, 보안 역량이 뚜렷하게 다르다. WORD는 네 모델 각각의 병목을 언어 차원에서 직접 해소한다.

### 2.1 네온 (Gemini 4 Neon) — 대규모 컨텍스트 아키텍트 · 깊이와 효율의 균형
- **모델 특성**: 512K~1M 컨텍스트로 대규모 저장소 전체를 한 번에 조망하며 빠른 처리와 비용 효율을 동시에 달성.
- **네온에게 필요한 것**:
  1. **계약 전용 투영(Contract-Only Projection)**: 수만 줄의 구현 본문(body)을 전부 읽지 않고도 함수의 타입, 정제 조건(`req`/`ens`), 권한 이펙트(`eff`), 상태 전이(Typestate)만 압축 JSON으로 즉시 로드하는 인터페이스 (`wordc inspect`).
  2. **의미 해시 기반 머클 그래프(Content-Addressed Merkle DAG)**: 함수의 의미 키와 계약, 메모리 사용 요약, 실제로 참조한 선언을 바탕으로 호출부의 재검증 여부를 결정한다.
  3. **무모호성 정규 문법(Zero-Ambiguity Canonical Syntax)**: 매크로 변형·포매팅 논쟁·암묵적 타입 변환을 제거해 대규모 컨텍스트 안의 토큰 노이즈를 극소화.

### 2.2 아스트라 (GPT-6.3 Astra) — 24시간 장기 자율 실행(Persistent Mode) · 초고추론 플래너
- **모델 특성**: 장시간 무인 자율 실행과 고난도 계획 수립에 강하지만, 컨텍스트가 커질수록(>272K) 토큰 비용이 급증하며, 장기 무인 실행 중 발생하는 **무한 루프·리소스 누수·조용한 상태 드리프트(Silent Drift)**가 치명적.
- **아스트라에게 필요한 것**:
  1. **초고밀도 토큰 효율성(Ultra-Low Token Tax)**: 계약으로 증명되는 속성에 대한 테스트·모킹 보일러플레이트와 라이프타임 주석(`'a`)을 줄여 토큰 소비량을 절감.
  2. **종료성(Totality) 및 프로토콜 정적 증명**: `diverge`를 선언하지 않은 반복문·재귀에는 감소 변량(`dec`, 카운팅 루프는 자동 합성)을 요구하고, 리소스에 선형 타입상태(`Channel@Closed -> Channel@Open -> consume`)를 부여해 신뢰 경계(`diverge`, `raw_mem`, `ffi`) 밖의 무한 루프·파일/소켓 누수·프로토콜 역전을 컴파일 단계에서 차단.
  3. **해시 기반 증분 검증**: 컴파일러는 사용자 전용 캐시에서 빌드, 환경, 의존성, 체크섬을 확인한 뒤 성공한 함수의 검증 결과와 논리적 의무 수를 복원한다. 재귀 그룹은 전체가 일치해야 한다. 모든 의존 단위가 검증을 통과하면 하향 변환과 최적화에서 재배치 가능한 IR을 재사용한다. 저장된 성공 기록은 독립적으로 검사할 수 있는 증명서가 아니다. `--no-cache`는 증명과 IR의 영속 캐시를 모두 끈다.

### 2.3 미토스 (Claude Mythos 5.2) — 제로데이 취약점 탐지 · 형식 보안 검증 전문가
- **모델 특성**: 기존 OS·브라우저의 수십 년 묵은 제로데이 취약점을 찾아내는 압도적 보안·수학적 추론 모델. 메모리 틈새(`unsafe`), 정수 경계 오류, 암묵적 부수효과, 논리 불변식 붕괴를 가장 집요하게 파고듦.
- **미토스에게 필요한 것**:
  1. **`unsafe` 블록 없음 + 명시적 신뢰 경계**: 배열 경계(`0 <= i < N`), 0 나눗셈(`d != 0`), 사전/사후 조건(`req`/`ens`), 선형 자원 정확-1회 소비(Use-After-Free / Double-Free / Leak)를 정적으로 검사. `raw_mem`·`ffi` 코드는 증명 대상이 아닌 신뢰 경계.
  2. **최소 권한 대수적 이펙트 격리(Least-Privilege Capability Effects)**: 모든 함수는 기본이 **완전 순수(`eff {}`)**이며, `io`, `fs`, `net`, `clock` 등 권한을 시그니처에 명시해야만 호출 가능. 서드파티 함수나 탈선한 에이전트 패치가 몰래 외부 통신·파일 접근을 시도하면 컴파일러가 즉시 차단(`E_EFFECT_DENIED`).
  3. **구체적 반례 공격 벡터(Counterexample Witness) 산출**: 검증 실패 시 내장 SMT 솔버가 계약이 깨지는 정확한 입력값(예: `{"x": -1}`, `{"idx": 4}`, `{"d": 0}`)을 즉시 추출해 공격·방어 관점의 엣지케이스를 단번에 봉합.

### 2.4 오푸스 (Claude Opus 5.5 / 5.6) — 고빈도 에이전틱 편집 · 고속 도구 루프 실행기
- **모델 특성**: 실전 코딩 에이전트 환경에서 `편집 → 검증 → 수정` 루프를 가장 빈번하게 고속 회전하며 멀티파일 엔지니어링을 수행.
- **오푸스에게 필요한 것**:
  1. **서브밀리초 편집-검증 피드백(Sub-ms Edit-Verify Loop)**: `cargo check`/`cargo test`의 수 초~수십 초 대기를 없애고, v0.1 측정 당시 캐시 히트 **84 µs (0.084 ms)**, 콜드 빌드 **~2 ms** 내외.
  2. **기계 판독 가능 구조화 진단 & 수리 힌트(`--format=agent`)**: 인간용 산문 에러 대신 `{"code", "fn", "line", "violated", "counterexample", "repair_hint"}` JSON을 반환해 오푸스가 1턴 만에 정확한 최소 패치를 생성하도록 지원.
  3. **국소 추론 우선 소유권(`own` / `view`, Zero Lifetime Fight)**: Rust처럼 한 줄 수정 시 파일 전반의 `'a` 라이프타임이 연쇄 붕괴하는 구조를 폐기하고, 소유권 이동(`own`)과 스코프 읽기 뷰(`view`)만으로 함수 경계 내부에서 국소 검증.

---

## 3. 3대 목표 달성 아키텍처

### 목표 1: 증명 우선, 명시적 신뢰 경계 (Proof-First with an Explicit Trusted Boundary)
기존 테스트는 입력 공간의 극히 일부(예시 몇 개)만 검사한다. WORD는 **명세(Specification)를 타입과 계약으로 쓰고 컴파일 타임에 증명**한다. 기능 정확성은 작성한 계약만큼만 보장된다.
- **내장 무의존성 QF_LIA SMT 솔버 (`crates/word-smt/src/lib.rs`)**: DPLL(T) 분기 + 정확한 정수 Chvátal-Gomory 정규화 + 등식 치환 + Fourier-Motzkin 소거 + Branch-and-Bound 모델 복원을 Rust 순수 코드로 내장.
- **자동 검증 항목**:
  - 정제 타입(`type Pos = i64{v > 0}`, `i64{v != 0}`) 및 함수 계약(`req`, `ens`)
  - Hoare 논리 기반 반복문 불변식(`inv` 진입/보존) + 종료 변량(`dec` 엄격 감소 및 비음수, `diverge` 미선언 시)
  - 배열 인덱스 경계(`0 <= idx < N`), 0 나눗셈(`d != 0`), 부호 있는 64비트 오버플로, 시프트 범위의 정적 증명
  - 선형 타입상태(`own Resource@State`, `view`, `transition`, `consume`): 누수·Use-After-Close·Double-Free·프로토콜 오류를 컴파일 단계에서 거부
  - 순수 기본 Capability 이펙트(`eff { ... }`): 선언·예산을 벗어난 부수효과를 거부
- **증명하지 않는 신뢰 경계**: `raw_mem`·`ffi` 코드, `diverge`, `stack_bound`, `rt.trap`, 인스턴스화되지 않은 제네릭, 호스트 OS, 컴파일러 구현 자체. `wordc verify --format=agent`의 `trust_assumptions`는 프로그램에서 사용한 신뢰 항목을 나열한다. 빈 목록이어도 컴파일러와 OS의 정확성은 별도로 전제한다.

### 현재 검증 범위와 코드 생성

검증기와 IR 변환기는 Typed HIR(`word_hir::build_hir`)을 정의, 호출 대상, 타입, 함수 요약의 단일 기준으로 사용한다. 일반 단일 파일 경로에서는 `word-cli`가 검증에 사용한 HIR을 `word-ir-lower`에 전달한다. [CI](.github/workflows/ci.yml)는 시드 2026으로 생성한 쿼리 1,000개를 Z3와 교차 검증한다. 이 검사는 솔버의 건전성을 증명하지 않는다.

[검증 예제](examples/verified_v1_showcase.word)는 입력 범위를 제한해 `i64` 오버플로를 막고 `x * x >= 0`과 좌표 범위에서 `0 <= y * w + x < w * h`를 증명한다. McCarthy 배열의 쓰기 후 읽기와 `inout` 사후 조건, XOR 상쇄, 비트 마스크 범위, IEEE-754 비교(`y < 0.5`이면 `y < 1.0`)도 다룬다. 비선형 산술과 부동소수점 추론은 일부 형태만 지원하며 증명할 수 없는 의무는 거부하거나 미확인으로 처리한다. `async`와 `dyn` 동적 디스패치는 지원하지 않는다.

[정적 클로저](README.md#static-closures)는 지역에서 호출하거나 `Fn`, `FnMut`, `FnOnce` 제약을 둔 매개변수로 전달한다. 컴파일러는 지역 변수와 필드의 선언 순서에 따라 캡처를 일반 인자로 펼치고 비공개 함수를 직접 호출한다. 호출 전에 대여와 소비 여부를 검사하며, 구체화된 본문에도 일반 함수와 같은 범위·효과·종료 검사를 적용한다. [Stage 5 비용 검사](bench/word3/README.md#stage-5-checks)는 여섯 가지 환경을 같은 인자를 명시한 수기 함수와 비교한다.

릴리스 최적화에는 mem2reg와 인라이닝이 포함되며 네이티브 코드 생성에는 선형 스캔 레지스터 할당기(linear scan register allocator)를 사용한다. [Phase 4 벤치마크](bench/BENCHMARK_PHASE4.md)에서 Apple M4의 WORD 릴리스 실행 시간 중앙값을 Apple clang `-O2`의 중앙값으로 나눈 비율은 `sum` 1.03x, `bsearch` 1.10x, `collections` 1.89x였다. 각 변형을 5회 측정했으며 1보다 크면 WORD의 실행 시간이 더 길다.

`wordc build --debug` 또는 `-g`를 지정하면 `linux-x64` ELF 실행 파일과 `macos-arm64` Mach-O 오브젝트에 함수 심볼과 DWARF v4 정보를 넣는다. 행 표는 함수 선언과 실행 문장을 원본 파일에 연결한다. 매개변수와 지역 변수의 위치는 프레임 기준 오프셋으로 기록하고, 인라인된 함수의 주소 범위와 호출 파일·행도 함께 기록한다. Apple Silicon Mac에서 실행 파일을 만들 때는 시스템 링커가 배치한 주소에 맞춰 행 표와 디버그 정보의 주소를 재배치한다. 기본 빌드에는 이 정보가 추가되지 않는다.

파서는 `ens`와 반환형의 정제 조건 안에서 `ret`를 결과 값으로 해석한다. 본문에서 `x +` 다음 줄에 `ret 0`이 오면 `ret`의 행과 열에 `E_PARSE`를 보고한다. `if`와 `match`는 값을 만드는 식으로 사용할 수 있다.

[WORD UI](std/word-ui/README.md)의 macOS Metal 호스트와 웹 Canvas 호스트는 `word-ui-draw`에서 생성한 같은 8워드 `DrawCmd` 형식을 읽는다. 현재 인코더가 생성하는 명령은 사각형과 둥근 사각형 두 종류다. 웹의 플랫폼 선택은 화면 크기와 입력 규칙을 바꾸는 시뮬레이션이다.

### 목표 2: 컴파일이 가볍고 빠른 언어 (Sub-ms, Zero-LLVM)
- **컴파일러 자체 경량화** — 외부 Rust 크레이트 없이 기계어를 직접 생성한다. macOS 실행 파일을 링크할 때는 시스템 `cc`가 필요하다. `wordc` 바이너리는 v0.1 당시 **711 KB**였으며 이후 크기가 증가했다([기준 측정](bench/BASELINE_M0.md)).
- **직접 네이티브 x86-64 ELF64 코드 생성** — `crates/word-codegen-x64`는 검증을 거친 IR에서 어셈블러와 외부 링커 없이 ELF64 실행 파일을 생성한다.
- **알파-정규화 머클 증명 캐시 (`crates/word-hash/src/proof.rs`, `cache.rs`)**: 지역 변수와 원점은 렉시컬 순서로 정규화한다. 호출부는 피호출부의 계약, 효과, 대여와 쓰기 요약에 의존한다. 재귀 그룹 안의 한 본문이 바뀌면 그룹 전체를 재검증한다.

### 목표 3: Rust vs Blood vs WORD 기술 비교

| 항목 | Rust | Blood (2026) | **WORD (v0.1 구현 및 아키텍처)** |
|---|---|---|---|
| **정확성 보장 방식** | 타입 + 광범위한 유닛 테스트(`cargo test`) | 정제 타입(경계) + 고속 모킹 테스트(`needs`) | 계약(`req`/`ens`) + 종료성(`dec`) + SMT 증명 (계약 밖 속성과 신뢰 경계는 테스트 필요) |
| **안전성 탈출구 (`unsafe`)** | 존재 (`unsafe` 블록) | 없음 (Zero `unsafe`) | `unsafe` 블록 없음 (`raw_mem`/`ffi` 이펙트가 신뢰 경계) + 선형 타입상태 + Capability 이펙트 격리 |
| **메모리·자원 관리** | Borrow Checker + `'a` 라이프타임 전투 | Generational Ref / Affine | **`own` / `view` 국소 선형 타입상태** (GC 0, `'a` 0, 런타임 오버헤드 0) |
| **무한 루프 방지** | 없음 (런타임 행/타임아웃) | 없음 | `diverge` 미선언 함수의 **컴파일 타임 종료성 증명 (`dec`)** |
| **이펙트 / 보안 격리** | 없음 (어디서든 I/O 가능) | `needs { Fs, Clock }` (테스트 모킹 중심) | **Pure-by-Default Capability Effect** (공급망/에이전트 탈선 봉쇄) |
| **에러 진단 출력** | 인간용 컬러 텍스트 | 인간용 텍스트 | **기계 판독 JSON + 구체적 SMT 반례(`witness`) + 수리 힌트** |
| **대규모 레포 인덱싱** | 전체 소스 파싱 필요 | 함수 단위 해시 | **Contract-Only Merkle JSON 투영 (`wordc inspect`)** |
| **컴파일러 백엔드** | LLVM (무겁고 느림) | LLVM / Native+WASM | **Zero-LLVM Direct x86-64 ELF64 방출** (단일 패스, 외부 링커 0) |
| **컴파일 속도 (동일 벤치마크)** | `157.37 ms` (`rustc -O`) | — | **콜드 `4.26 ms` (내부 `1.83 ms`), 캐시 재검증 `0.084 ms` (v0.1 당시, §4)** |
| **생성 바이너리 크기** | `337,936 B` (330 KB, stripped) | — | **`1,363 B` (v0.1 당시, §4, 런타임 경계검사 0개)** |

---

## 4. 실측 검증 결과 (WORD v0.1 프로토타입)

동일한 산술·클램프·안전 나눗셈·루프 합산·배열 합산 로직을 `examples/verified_showcase.word`와 `bench/rust_equiv.rs`로 작성해 당시 머신(`linux/x86_64`)에서 직접 비교 측정하였다. 아래 수치는 v0.1 당시 값이며 현재 컴파일러의 값이 아니다.

1. **출력 일치성**: 두 바이너리 출력 바이트 단위 100% 동일 (`100 / 25 / 5050 / 150 / 1`).
2. **컴파일 속도 & 바이너리 크기**:
   - `rustc -O -C strip=symbols`: **157.37 ms**, **337,936 bytes** (런타임 `assert!` 포함)
   - `wordc build` (콜드, SMT 증명 + x86-64 방출): 프로세스 기준 **4.26 ms** (내부 `parse 128µs + verify 2176µs + codegen 103µs`), **1,363 bytes** (**36.9× 빠름, 247.9× 작음**)
   - `wordc verify` (머클 캐시 히트): 내부 **84 µs (총 365 µs)**
3. **정적 결함 차단 (`examples/bug_counterexamples.word`, 351 µs 소요)**:
   - `bad_abs` → `[E_POSTCOND_FAIL]` 반례: `{"x": -1}`
   - `bad_index` → `[E_BOUNDS_UNPROVEN]` 반례: `{"idx": 4}`
   - `bad_div` → `[E_DIV_BY_ZERO]` 반례: `{"d": 0}`
   - `infinite_loop` → `[E_LOOP_NO_PROGRESS]` 반례: `{"i": 0, "n": 1}`
   - `sneaky_pure` → `[E_EFFECT_DENIED]` `eff { io }` 누락 차단
   - `bad_resource` → `[E_RESOURCE_LEAK]` 미소비 선형 자원 `File@Closed` 차단

---

## 5. Anthropic Rattle (`ts-rattle`, `Bob`)에서 배운 점 & WORD의 차별화

2026년 12월 공개된 Anthropic의 형식 검증 시스템 언어 **Rattle (`anthropics/rattle`)**과 그 활용 사례에서 얻은 교훈을 WORD v0.3에 반영했다. 해당 외부 프로젝트의 소스는 이 저장소에 없으므로 성능 비교 수치는 싣지 않는다.

### Rattle에서 배운 점
1. **형식 검증 기반 런타임 체크 제거 → 작고 빠른 바이너리**: 컴파일 타임에 경계·매개변수 유효성을 증명하면 옵티마이저가 모든 런타임 검사를 제거해 바이너리가 극도로 작고 빨라진다.
2. **제로-glibc 정적 ELF 바이너리**: C 런타임/동적 링커를 제거해 서브밀리초 부팅과 KB~1MB급 단일 바이너리를 달성한다.
3. **에이전트 친숙 문법(Rust 계열 표면 문법)**: 프론티어 모델이 이미 강한 사전 지식을 가진 간결한 문법이 대규모 코드 재작성 성공률을 결정한다.

### WORD가 Rattle과 다르게 택한 지점
1. **통합 대수적 이펙트 시스템 (`eff { io, os, mem, net, clock }`)**: Rattle README의 Open Questions에 남아 있는 "시스템 콜/패닉/종료성을 하나의 이펙트 시스템으로 통합" 문제를 WORD는 순수 기본(`eff {}`) Capability 시스템으로 선제 구현했다.
2. **에이전트 작성 용이성 (Zero Proof Script)**: Rattle은 AnTT(Cubical Type Theory) + Bazel 기반인 반면, WORD v0.3은 **`let` 타입 추론**, **카운팅 루프 불변식·종료성 자동 합성(`while i < N`)**, **SMT 자동 증명 + JSON 반례**로 증명 스크립트 없이 에이전트가 자연스럽게 작성한다.
3. **병렬 멀티에이전트 개발 네이티브 지원 (`wordc parallel-check`)**: Polonius 전역 빌림 검사·파일 단위 충돌 대신 **함수 단위 알파-정규화 머클 계약 해시(`contract_hash`)**로 두 에이전트의 동시 편집이 충돌·계약 파손 없이 자동 병합 가능한지 검사한다 (v0.3 당시 **254 µs**).

---

## 6. 실전 적용: Houston (`hstn`) → WORD (`word-hstn`) 재작성 실험

[`207studio-oss/houston`](https://github.com/207studio-oss/houston)의 핵심 엔진(`hstn-core`)과 `hstn-rustc` 프론트엔드 심을 WORD로 재작성하는 실험을 했다. 재작성한 `word-hstn` 소스와 비교 대상이 이 저장소에 없어 재현할 수 없으므로 비교 수치는 삭제했다.

---

## 7. WORD v0.4: 유니버셜 + 베어메탈 + 초기 셀프호스팅 실측

단일 검증된 `.word` 코드베이스가 **OS 없는 베어메탈 x86-64**, **엄격한 W^X 리눅스 x86-64**, 그리고 **유니버셜 WebAssembly 1.0 (`.wasm`)**으로 동시 컴파일되며, 순수 WORD로 작성한 초기 Stage 1 컴파일러 프로토타입까지 시험했다. 이 절의 수치는 v0.4 당시 값이다.

### 7.1 단일 소스 3-타겟 유니버셜 빌드 실측 (`examples/universal_types.word` + `examples/universal_app.word`)
- `import`, `struct`, `enum`, `match`, `break`, 7+ 인자 SysV ABI를 모두 포함한 동일 코드를 3개 타겟으로 무의존 빌드·실행:
  1. **`--target=linux-x64` (엄격한 W^X ELF64)**: `1,759 B` (`readelf -Wl` 확인: `PT_LOAD R-X` @ `0x400000` + `PT_LOAD RW-` `.bss` @ `0x600000` + `PT_GNU_STACK RW-` NX 스택), 네이티브 실행 종료 코드 **`42`**.
  2. **`--target=baremetal-x64` (프리 스탠딩 플랫 바이너리)**: `1,370 B` (빌드 `2.29 ms`, OS/ELF 가정 0, `hw.rdtsc`·`hw.mmio_read64/write64` 지원).
  3. **`--target=wasm32` (WebAssembly 1.0)**: `668 B` (코드젠 `87 µs`, 전체 `2.25 ms`), Node.js 22 실기 실행 결과 `main() = 42`.

### 7.2 Stage 1 셀프호스팅 (초기 프로토타입, 제거됨)
초기 Stage-1 프로토타입은 저장소에서 제거되었고 `selfhost/wordc_bootstrap.word`로 대체되었다. CI는 이 파일로 Stage 2와 Stage 3 바이너리가 바이트 동일함을 `cmp`로 확인한다. 범위는 `linux-x64`와 언어의 핵심 부분집합이며 SMT 검증기는 포함하지 않는다.

### 7.3 멀티에이전트 병렬 병합 & 건전성 보강
- **`wordc parallel-merge`**: 두 에이전트의 동시 함수 편집을 자동 3-way 병합 + 즉시 SMT 재검증 (`1,480 µs`, `"status": "merged_and_proven"`).
- **`wordc inspect examples/`**: 워크스페이스 전체 `structs`/`enums`/`resources`/`callees`/`ret_refinement` Contract+DAG JSON 추출 (`1,432 µs`).
- **미토스 건전성 회귀 차단**: `if (x * x) > 10 { ret 1 } else { ret x }` (`ens ret >= 0`) 불투명 분기 거짓 통과 버그가 `E_POSTCOND_FAIL` 반례 `{ x = -1 }` (`112 µs`)로 완전 차단됨.

### 7.4 에이전트 재감사 기록 (자체 보고, v0.3 → v0.4)

저장소에서 재현할 수 없는 당시 기록이며 외부 인증이 아니다.

| 에이전트 | v0.3 판정 | **v0.4 재감사 판정** | 핵심 평가 및 v1.0 필수 잔여 과제 |
|---|---|---|---|
| **네온 (Gemini 4 Neon)** | Conditional Accept | **Accept (승인)** | 다중 파일 `import`, `inspect <dir>` DAG, `parallel-merge`, 원자적 `ProofCache` 모두 해소. v1.0: AST 스팬 기반 병합 + `flock`. |
| **오푸스 (Claude Opus 5.6)** | Conditional Accept | **Accept (승인)** | `struct`/`enum`/`match`/`break`, 7+ 인자 ABI, `import`, `parallel-merge` 해소. v1.0: 문자 리터럴·슬라이스·식 `match`·중첩 필드. |
| **아스트라 (GPT-6.3 Astra)** | Conditional Accept | **Conditional Accept** | 3타겟 빌드·언어 확장은 우수하나, `crates/word-codegen-wasm/src/lib.rs`의 고정 선형메모리 오프셋(`64`, `$sp` 미사용) 중첩 호출 덮어쓰기 버그, enum 완전성, Stage 1 자기 컴파일 범위 확장이 v1.0 필수. |
| **미토스 (Claude Mythos 5.2)** | **Reject (거부)** | **Conditional Accept (v0.4 한정)** | v0.3 치명적 결함 3건(`Unknown` 도입, 불투명 분기 제거, `INT64_MIN/-1`) 및 W^X ELF64 봉합 확인. v1.0 필수: QF_BV 64비트 오버플로 검증, `match`/호출부/루프 SSA·선형자원 병합, `LinExpr` `checked_*`, PIE + 안전한 슬라이스. |

---

## 8. WORD v1.0 릴리스 — 바이너리 크기 기록과 자체 감사 노트

### 8.1 출력 바이너리 크기 (v1.0 당시 측정값, `fn main() -> i64 { ret 42 }`)
Dead-Function Elimination(DCE) + Static PIE(`ET_DYN`) + 조건부 `.bss`/Data + WASM Type 중복 제거를 적용했다. 현재의 상한은 `crates/word-codegen/src/lib.rs`의 `test_all_six_minimal_binary_size_budgets`가 검사한다.

| 컴파일러 | 타겟 / 보안 속성 | 바이너리 크기 |
|---|---|---|
| **WORD v1.0 (`wordc --target=linux-x64`)** | **Static PIE (`ET_DYN`) · W^X (`R-X`) · NX 스택** | **`210 B`** (`0.45 ms` 빌드) |
| **WORD v1.0 (`wordc --target=wasm32`)** | **WebAssembly 1.0 (`.wasm`, 동적 `$sp`)** | **`64 B`** (`0.39 ms` 빌드) |
| **WORD v1.0 (`wordc --target=baremetal-x64`)** | **PIC 프리 스탠딩 플랫 바이너리** | **`27 B`** (`0.39 ms` 빌드) |
| **50M 배열 조회 (`bench/bounds_rattle_bench.word`)** | Static PIE W^X (`bounds_eliminated=1`) | **`848 B`** (당시 `bench/bounds_rattle_bench.rs` 빌드는 `337 KB`) |

### 8.2 v1.0 건전성·에이전트 편의성 핵심 봉합 (`examples/v1_soundness_regressions.word`, 14종 공격 `3.3 ms` 전량 차단)
1. **SMT 완전 검사 산술 (`crates/word-smt/src/lib.rs`)**: `LinExpr`의 모든 `saturating_*` 제거 → `checked_*` `i128` + `Unknown` 전파 + DPLL 분기 예산(256).
2. **64비트 오버플로 건전성 (`crates/word-verify/src/lib.rs`)**: 모든 `+`/`-`/`*`/단항 `-`/`sat_sub`에 `[i64::MIN, i64::MAX]` 정적 증명(`E_INT_OVERFLOW`) + 명시적 `wrapping_add`/`wrapping_sub`/`wrapping_mul`.
3. **제어 흐름·구조체·선형 자원 건전성**: `while` 진입·반복 조건식 검증, `break` 시 루프 불변식 `E_LOOP_INV_BREAK` 검증, `while` 내 가변 구조체 호출 심층 havoc(`collect_assigned_vars_deep`), 가변 구조체 `ens_subst` post-call SSA 바인딩(모순 위조 차단), `enum` 망라성(`E_NON_EXHAUSTIVE_MATCH`), `match` SSA·선형 자원 병합, 추론 선형 리소스 `Own` 자동 승격.
4. **타깃·메모리·권한 격리**: `wasm32`/`baremetal-x64` 타깃 가드(`E_TARGET_UNSUPPORTED`), `mem.alloc`-추적 버퍼만 `eff { mem }` 허용(비추적 원시 포인터는 명시적 `eff { raw_mem }` 격리), `os.argv`는 `os.argc()` 바인딩 및 `0 <= idx < argc` 증명 필수.
5. **에이전트 작성 편의성**: 문자 리터럴(`'a'`, `'\n'`), `let x = fn_call()` 반환형 추론, 단락 `&&`/`||` 흐름 민감 검증(선형 자원 분기·SSA havoc 포함), `parallel-merge`의 `fn`/`struct`/`enum` 완전 3-way 병합, `ProofCache::save` 락파일 배타 제어.

### 8.3 에이전트 감사 기록 (자체 보고)

저장소에서 재현할 수 없는 당시 기록이며 외부 인증이 아니다.

| 에이전트 | v0.3 | v0.4 | v1.0 (1차) | **v1.0 (최종)** | 최종 검증 요약 |
|---|---|---|---|---|---|
| **네온 (Gemini 4 Neon)** | Conditional | Accept | **Accept** | **Accept (승인)** | 주석·문자열 안전 `parallel-merge`, `inspect <dir>` 에러 보고, 락파일 캐시, `210B/64B/27B` DCE 확인 |
| **오푸스 (Claude Opus 5.6)** | Conditional | Accept | Conditional | **Accept (승인)** | 추론 리소스 `Own` 승격, `struct`/`enum` 3-way 병합, 문자 리터럴·단락 `&&`/`||` 검증·Stage 1 확인 |
| **아스트라 (GPT-6.3 Astra)** | Conditional | Conditional | Conditional | **Accept (승인)** | WASM 동적 `$sp`·단락평가·Data 섹션, `mem.*` 타깃 가드, `while` 가변 구조체 심층 havoc, `enum` 망라성 확인 |
| **미토스 (Claude Mythos 5.2)** | **Reject** | Conditional | **Reject** | **Accept (승인)** | `checked_i128` SMT, 64비트 오버플로, `while` 조건·`break` 불변식, `ens_subst` post-call SSA, `raw_mem`/`os.argv`, Static PIE W^X 확인 |

### 8.4 v1.1 추가 개선 (v1.0.1 감사 권고 반영)
1. **건전성 마이너 하드닝 (`examples/v1_soundness_regressions.word`, 16종 공격 `2.93 ms` 전량 차단)**:
   - `StmtKind::Assign`·`If`·`Match`·`While`에서 재대입된 버퍼 변수의 `buf_caps` 자동 무효화 (`attack_buf_reassign_oob` → `E_EFFECT_DENIED`).
   - `while` 조건식 `cond` 내 가변 구조체 호출도 `collect_expr_mutated_structs`로 심층 havoc (`attack_while_cond_mut_struct` → `E_DIV_BY_ZERO`).
   - `mem.alloc`에 Linux `mmap` 실패(`[-4095, -1]`) fail-closed 런타임 가드(20 B, exit 137) 추가.
2. **SMT 가속 & 에이전트 작성 편의성 향상**:
   - `crates/word-smt/src/lib.rs`: 수학적으로 정확히 동치(equisatisfiable)인 고립 박스 변수 `O(N)` 가지치기 도입 → 대형 입력 검증 시간 단축, `bounds_rattle_bench` 전체 빌드 `2.14 ms`.
   - `crates/word-verify/src/lib.rs`: `if A && B`에서 선형 조건과 불투명 호출이 섞여도 `then` 분기에 선형 연언만 건전하게 추출(`extract_then_conjuncts`).
   - `crates/word-codegen-x64/src/lib.rs`: **1-인자 자동 길이 `io.write_str("...")`** 추가(수동 바이트 길이 계산 제거), Rust 컴파일러 경고 **0건**.

### 8.5 향후 v2.0 로드맵
- Stage 2 완전 자기 컴파일(바이트 동일 부트스트랩) 및 대수적 데이터 타입(ADT)·검증 슬라이스. 부트스트랩 고정점은 이후 `selfhost/wordc_bootstrap.word`에서 달성되었다.

---

## WORD v2.0 — Mega-Repo & 6-Platform Direct Native Compiler (`3 ISA × 4 Containers`)

### 1. Architecture (7 Zero-Dependency Crates at v2.0)
The layout below describes v2.0. The current workspace has 26 crates, including three verifier libraries (see `README.md`).

- `crates/word-ast`: `Span { file_id, line, col }`, `SourceMap`, `pub`, `use`, `const`, `u8`, `Slice<T>`, explicit `enum` discriminants, struct `defaults`, nested `a.b.c = v`, `[val; N]`, `for i in lo..hi` / `lo..=hi` (overflow-safe peeled last iteration), `StmtKind::LetMatch`, multiline `"""..."""`, qualified struct literals.
- `crates/word-smt`: Checked `i128` QF_LIA SMT solver with Cone-of-Influence (COI) O(E) slicing, O(N) equality substitution, isolated box-variable pruning, deterministic work budgets.
- `crates/word-hash`: Pure-`std` NIST FIPS 180-4 SHA-256, domain-separated ABI and v3 proof keys, validated success records and same-directory atomic replacement for proof and IR caches.
- `crates/word-pkg`: Zero-dep `Word.toml` workspace/crate manifest parser, deterministic Kahn topological DAG (`E_CYCLE`, `E_DEP_MISSING`), visibility & anti-spoofing (`E_VISIBILITY_DENIED`, `E_PRIVATE_IN_PUBLIC`), target crate filtering, cross-crate BFS link-time DCE.
- `crates/word-verify`: Per-crate `allowed_effects` capability budgets (`E_CAP_BUDGET_EXCEEDED`, capability audit), zero-copy `Slice<T>`/`u8` bounds verification (ZERO `raw_mem`), fixed-point `.rodata`/`view` mutability protection (including opaque cross-crate stubs), UAF tracking across `if`/`match`/`LetMatch`/`while` and derived slices, checked shifts (`0..64`), struct return `ens ret.<field>` propagation, v1 soundness regressions intact.
- `crates/word-codegen`: 100% deterministic `BTreeMap` lowering across **3 ISAs (`x86-64`, `AArch64`, `WASM32`) × 4 Containers (`ELF64`, `PE32+`, `Mach-O 64`, `WASM32`) + C11 ABI `.h` header generator** covering all 6 platforms + bare-metal:
  - Minimal `ret 42` sizes: **Linux x64 PIE `206 B`**, **Linux/Android ARM64 PIE `196 B`**, **Web WASM32 `61 B`**, **Bare-Metal x64 `23 B`**, **Windows PE32+ `.exe` `1,536 B`**, **macOS/iOS ARM64 Mach-O `.o` `264 B`**.
- `crates/word-cli`: `wordc ws verify|build|inspect|audit|parallel-merge` with 8-target fan-out, parallel DAG verification, strict fail-closed exit codes (`0/1/2/3/4`), and RFC 8259 JSON diagnostics.
- `std/word-ui`: Pure WORD v2.0 platform-neutral layout + 8-word GPU `DrawList` + SafeArea/`Cmd↔Ctrl` core (`word-ui-core` pure `[]`, `word-ui-draw` `["mem"]`; at v2.0: 169 obligations, 24 bounds checks eliminated, all 8 targets built in 0.51s).

### 2. Agent Audit Notes on WORD v2.0 (historical, self-reported)

Not reproducible from this repository and not an external certification.

- **Neon (Gemini 4)**: `Accept` (8-target `ws parallel-merge`, `pub` ABI transitive hashing, `resolve_type` dep isolation, external stub cache skip verified)
- **Astra (GPT-6.3)**: `Accept` (`pe64` `sat_sub`/conditional `VirtualFree`, `macho64` `flags=0`, Apple `pub fn` DCE roots, `aarch64` `bool` ABI mask, `io.print_i64`, 6 minimal size budgets verified)
- **Mythos (Claude 5.2)**: `Accept` (`view`/`.rodata` laundering, `if`/`match`/`while` UAF + derived slices, anti-spoofing, capability audit, opaque external stub fail-closed RO/free verified)
- **Opus (Claude 5.6)**: `Accept` (`StmtKind::LetMatch`, peeled `for lo..=hi`, struct return `ens ret.<field>`, `--format agent` + parse `line:col` + 8-target hints verified)

---

## WORD v2.1 — 1-Shot DX, Payload Tagged Unions, POSIX `fs`/`net`/`os`

### 1. WORD v2.1 Compiler Upgrades (0 External Deps)
- **DX fixes from in-house agent coding trials (self-reported)**:
  - Fixed 4 observed frictions: (1) exact QF_LIA Euclidean constant division/modulo axioms (`binary_search` half-open `[lo, hi)` 1-shot proven), (2) untyped `let`/`LetMatch` struct/enum inference parity across all 4 codegen backends, (3) line-agnostic `Consumed(_)` linear merge across `match` arms, (4) nonlinear `a * b` interval propagation into SMT.
- **Payload Tagged Unions**: `enum Event { Delta(Slice<u8>) = 1, Err(i64) = 500, Done = 2 }` + `match`/`LetMatch` pattern bindings across `word-ast`, `word-hash`, `word-pkg`, `word-verify` (with `.rodata`/`view` anti-laundering), all 4 codegen backends (`x64`/`wasm`/`pe64`/`aarch64`), and C11 `.h` header (`_Static_assert` verified).
- **Verified POSIX `fs.*` / `net.*` / `os.exec_sh` (ZERO `raw_mem`)**: 11 syscalls (`fs.open/read/write/close`, `net.tcp_listen/accept/connect/send/recv/close`, `os.exec_sh`) on Linux x64 & ARM64/Android at v2.1 (for current target support see `std/word-std/crates/*/Word.toml`), exercised by `examples/v2_1_showcase.word` (at the time: `3,772 B` Linux x64, `WORD_V21_ALL_PASS`, `exit=42`).
- **Live WORD-WASM UI Shell** — The v2.1 demo embedded a 1,716-byte standalone layout module. The current [Canvas and Metal hosts](std/word-ui/README.md) build the workspace draw encoder instead.
