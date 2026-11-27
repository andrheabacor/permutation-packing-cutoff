import PackingCutoff

open PackingCutoff

/-- Convert the positions-in-rank-order encoding back to the printed one-line pattern. -/
private def oneLine (positions : List Nat) :=
  (List.range positions.length).map fun i => positions.idxOf i + 1

example : oneLine (row 0 4 0 0) =
    [1,3,4,7,8,11,12,15,16,19,2,22,5,6,9,10,13,14,17,18,20,21] := by decide

example : oneLine (row 0 4 1 0) =
    [1,2,3,7,8,11,12,15,16,19,4,22,5,6,9,10,13,14,17,18,20,21] := by decide

example : packingCount 22 10 6 (row 0 4 0 0) = 518400 ∧
    packingCount 22 10 6 (row 0 4 1 0) = 532800 ∧
    packingCount 22 10 7 (row 0 4 0 0) = 24883200 ∧
    packingCount 22 10 7 (row 0 4 1 0) = 26107200 := by
  change packingCount (span 0 4) (overlap 4) 6 _ = _ ∧
    packingCount (span 0 4) (overlap 4) 6 _ = _ ∧
    packingCount (span 0 4) (overlap 4) 7 _ = _ ∧ packingCount (span 0 4) (overlap 4) 7 _ = _
  simp only [actual_count (p := 0) (n := 4) (g := 0) (j := 6) (by decide) (by decide),
    actual_count (p := 0) (n := 4) (g := 1) (j := 6) (by decide) (by decide),
    actual_count (p := 0) (n := 4) (g := 0) (j := 7) (by decide) (by decide),
    actual_count (p := 0) (n := 4) (g := 1) (j := 7) (by decide) (by decide)]
  decide

/-- info: 'PackingCutoff.arbitrary_delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackingCutoff.arbitrary_delay

/-- info: 'PackingCutoff.length_dependent_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackingCutoff.length_dependent_lower_bound

/-- info: 'PackingCutoff.no_universal_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackingCutoff.no_universal_cutoff
