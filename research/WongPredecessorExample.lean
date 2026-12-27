import WongPredecessors

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example : wongTerm 50 = 72 ∧ wongTerm 51 = 6 := by decide +kernel

example : (6 : ℕ).minFac * 6 = 12 := by decide
