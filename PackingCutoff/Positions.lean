import PackingCutoff.Family

namespace PackingCutoff

theorem upto_anchors (r k : Nat) : upto (anchors r) k = List.range' r (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [upto, ih, show 2*(k+1) = (2*k+1)+1 by omega, List.range'_1_concat, List.range'_1_concat]
    simp [anchors, pair, first, last, Nat.add_assoc]

theorem count_pieces {α : Type} [BEq α] (a : α) (H C B : Nat → List α) (k : Nat) :
    (pieces H C B k).count a =
      (upto (fun i => H i ++ C i) (k+1)).count a + (upto B k).count a := by
  induction k with
  | zero => simp [pieces, upto]
  | succ k ih =>
    rw [pieces, upto.eq_2 (f := fun i => H i ++ C i) (k+1), upto.eq_2 (f := B) k]
    simp only [List.count_append] at ih ⊢
    omega

theorem count_own (n g r a k : Nat) :
    (upto (fun i => headRun n g r i ++ endRun r i) k).count a =
      (List.range' r (2*k)).count a + (if g < k then [spare n r].count a else 0) := by
  induction k with
  | zero => simp [upto]
  | succ k ih =>
    rw [upto, List.count_append, ih, show 2*(k+1) = (2*k+1)+1 by omega,
      List.range'_1_concat, List.range'_1_concat]
    by_cases he : k = g
    · subst g; simp [headRun, endRun, extra, first, last, List.count_cons, Nat.add_comm, Nat.add_left_comm]; omega
    · by_cases h : g < k
      · have h' : g < k+1 := by omega
        simp [headRun, endRun, extra, he, h, h', first, last, Nat.add_comm, Nat.add_left_comm]
      · have h' : ¬ g < k+1 := by omega
        simp [headRun, endRun, extra, he, h, h', first, last, Nat.add_comm, Nat.add_left_comm]

theorem split_range (r a b : Nat) :
    List.range' r (a+b) = List.range' r a ++ List.range' (r+a) b := by
  simp

/-- A single prescribed window is a genuine permutation of exactly its positions. -/
theorem row_perm (n g r : Nat) (hg : g ≤ n) : (row n g r).Perm (List.range' r (span n)) := by
  apply List.perm_iff_count.mpr
  intro a
  rw [row, List.count_append, List.count_append, count_pieces, count_own, if_pos (by omega)]
  have eq := congrArg (List.count a) (upto_anchors (r+step n) (n+1))
  rw [upto, List.count_append] at eq
  rw [span, split_range r (step n), show step n = overlap n + 2 from rfl,
    split_range r (overlap n) 2]
  simp only [List.count_append]
  change _ = (List.range' r (2*(n+1))).count a +
    ([spare n r,tip n r].count a) + (List.range' (r+step n) (2*(n+1))).count a
  have et : [spare n r, tip n r].count a = [spare n r].count a + [tip n r].count a :=
    List.count_append (l₁ := [spare n r]) (l₂ := [tip n r]) ..
  unfold step at eq ⊢
  omega

def clim (r width : Nat) (w : List Nat) := w.filter (fun a => decide (r ≤ a ∧ a < r+width))
def after (start : Nat) (w : List Nat) := w.filter (fun a => decide (start ≤ a))
def size (n j : Nat) := j * step n + overlap n

theorem size_succ (n j : Nat) : size n (j+1) = step n + size n j := by
  simp [size, Nat.add_mul, Nat.add_comm, Nat.add_left_comm]

theorem count_range (a r k : Nat) : (List.range' r k).count a =
    if r ≤ a ∧ a < r+k then 1 else 0 := by
  exact List.count_range_1'

/-- Projection onto a window and the remaining positions is exactly the merge relation. -/
theorem join_cuts {n r : Nat} {l v w : List Nat} (hw : ∀ a ∈ w, r ≤ a) :
    Join (color n r) l v w ↔ clim r (span n) w = l ∧ after (r+step n) w = v := by
  rw [join_iff_filter]
  have left : w.filter (fun a => color n r a != .fresh) = clim r (span n) w := by
    apply List.filter_congr; intro a ha
    have low := hw a ha
    by_cases h : a < r+step n
    · have hi : a < r + span n := by unfold span; omega
      simp [color,h,low,hi]
    · by_cases hi : a < r + span n <;> simp [color,h,low,hi]
  have right : w.filter (fun a => color n r a != .old) = after (r+step n) w := by
    apply List.filter_congr; intro a _
    by_cases h : a < r+step n
    · simp [color,h,show ¬r+step n ≤ a by omega]
    · by_cases hi : a < r+span n <;> simp [color,h,hi,show r+step n ≤ a by omega]
  rw [left,right]

theorem packs_perm {n g j r : Nat} {w : List Nat} (hg : g ≤ n) (h : Packs n g j r w) :
    w.Perm (List.range' r (size n j)) := by
  induction j generalizing r w with
  | zero =>
    change w = front n g 0 r at h
    subst w
    simpa only [front, size, Nat.zero_mul, Nat.zero_add, overlap] using
      (show (upto (anchors r) (n+1)).Perm (List.range' r (2*(n+1))) by rw [upto_anchors])
  | succ j ih =>
    obtain ⟨v,hv,hw⟩ := h
    have pv := ih hv
    have e := join_iff_filter.mp hw
    apply List.perm_iff_count.mpr; intro a
    by_cases ho : a < r + step n
    · have keep : (color n r a != .fresh) = true := by simp [color,ho]
      have hc := List.count_filter (l := w) (p := fun t => color n r t != .fresh) (a := a) keep
      rw [e.1, (row_perm n g r hg).count_eq, count_range] at hc
      rw [← hc, count_range, size_succ]
      unfold span size; split <;> split <;> omega
    · have keep : (color n r a != .old) = true := by
        by_cases hi : a < r+span n <;> simp [color,ho,hi]
      have hc := List.count_filter (l := w) (p := fun t => color n r t != .old) (a := a) keep
      rw [e.2, pv.count_eq, count_range] at hc
      rw [← hc, count_range, size_succ]
      split <;> split <;> omega

theorem range_bounds {a r k : Nat} (h : a ∈ List.range' r k) : r ≤ a ∧ a < r+k := by
  obtain ⟨i,hi,he⟩ := List.mem_range'.mp h
  simp at he; omega

theorem after_perm {r s k : Nat} {w : List Nat} (hw : w.Perm (List.range' r (s+k))) :
    (after (r+s) w).Perm (List.range' (r+s) k) := by
  have h := hw.filter (fun a => decide (r+s ≤ a))
  rw [split_range r s k, List.filter_append] at h
  have h₁ : (List.range' r s).filter (fun a => decide (r+s ≤ a)) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro a ha
    have := range_bounds ha; simp; omega
  have h₂ : (List.range' (r+s) k).filter (fun a => decide (r+s ≤ a)) = List.range' (r+s) k := by
    apply List.filter_eq_self.mpr; intro a ha; simp [(range_bounds ha).1]
  simpa [after,h₁,h₂] using h

theorem clim_after (r s k : Nat) (hr : s ≤ r) (w : List Nat) :
    clim r k (after s w) = clim r k w := by
  unfold clim after
  rw [List.filter_filter]
  apply List.filter_congr; intro a _
  by_cases h : r ≤ a ∧ a < r+k
  · simp [h, show s ≤ a by omega]
  · simp [h]

theorem packs_one {n g r : Nat} {w : List Nat} : Packs n g 1 r w ↔ w = row n g r := by
  rw [packs_normal, front_step]
  simp [tails, insertions, row, anchors, block, gap, List.append_assoc]

/-- The literal mathematical predicate: a permutation of all positions with the
    specified rank order in every prescribed consecutive window. -/
def Actual (n g j r : Nat) (w : List Nat) : Prop :=
  w.Perm (List.range' r (size n j)) ∧
  ∀ u < j, clim (r + u * step n) (span n) w = row n g (r + u * step n)

theorem actual_iff {n g j r : Nat} {w : List Nat} (hg : g ≤ n) (hj : 0 < j) :
    Actual n g j r w ↔ Packs n g j r w := by
  cases j with
  | zero => omega
  | succ k =>
    induction k generalizing r w with
    | zero =>
      rw [packs_one]
      have sz : size n 1 = span n := by simp [size,span]
      constructor
      · rintro ⟨hp,h⟩
        have eq := h 0 (by omega)
        simp only [Nat.zero_mul,Nat.add_zero] at eq
        have e : clim r (span n) w = w := by
          apply List.filter_eq_self.mpr; intro a ha
          rw [sz] at hp
          simp [range_bounds (hp.mem_iff.mp ha)]
        rwa [e] at eq
      · rintro rfl
        refine ⟨sz ▸ row_perm n g r hg, ?_⟩
        intro u hu; have : u=0 := by omega
        subst u; simp only [Nat.zero_mul,Nat.add_zero]
        apply List.filter_eq_self.mpr; intro a ha
        simp [range_bounds ((row_perm n g r hg).mem_iff.mp ha)]
    | succ k ih =>
      have shift (u : Nat) : r + (u+1)*step n = r+step n + u*step n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      constructor
      · rintro ⟨hp,hw⟩
        have base := hw 0 (by omega)
        simp only [Nat.zero_mul,Nat.add_zero] at base
        have pv := after_perm (size_succ n (k+1) ▸ hp)
        have next : Actual n g (k+1) (r+step n) (after (r+step n) w) := by
          refine ⟨pv,?_⟩
          intro u hu
          rw [clim_after _ _ _ (by omega), ← shift]
          exact hw (u+1) (by omega)
        exact ⟨_,(ih (by omega)).mp next,(join_cuts (fun a ha => (range_bounds (hp.mem_iff.mp ha)).1)).mpr ⟨base,rfl⟩⟩
      · intro h
        have hp := packs_perm hg h
        obtain ⟨v,hv,join⟩ := h
        have cuts := (join_cuts (fun a ha => (range_bounds (hp.mem_iff.mp ha)).1)).mp join
        have raw := (ih (by omega)).mpr hv
        refine ⟨hp,?_⟩
        intro u hu
        cases u with
        | zero => simpa using cuts.1
        | succ u =>
          rw [shift]
          have eq := raw.2 u (by omega)
          rw [← cuts.2, clim_after _ _ _ (by omega)] at eq
          exact eq

end PackingCutoff
