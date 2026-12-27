use crate::state::VerifyState;
use crate::UnitCx;
use std::collections::BTreeSet;
use word_smt::Formula;

impl UnitCx<'_, '_> {
    pub(crate) fn join_sequence(&self, condition: &Formula, yes: &str, no: &str) -> String {
        self.theory.borrow_mut().ite(condition.clone(), yes, no)
    }

    pub(super) fn join_cells(
        &self,
        st: &mut VerifyState,
        arms: [&VerifyState; 2],
        modified: &BTreeSet<String>,
        condition: &Formula,
    ) {
        for key in modified.iter().filter(|key| key.ends_with(".$cells")) {
            if let (Some(yes), Some(no)) = (arms[0].ssa_map.get(key), arms[1].ssa_map.get(key)) {
                let merged = self.join_sequence(condition, yes, no);
                st.bind_ssa(key.clone(), merged);
            }
        }
    }
}
