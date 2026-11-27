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

theorem count_own (p n g r a k : Nat) :
    (upto (fun i => headRun p n g r i ++ endRun r i) k).count a =
      (List.range' r (2*k)).count a +
      (if 0 < k then (List.range' (spare n r) p).count a else 0) +
      (if g < k then [spare n r+p].count a else 0) := by
  induction k with
  | zero => simp [upto]
  | succ k ih =>
    rw [upto, List.count_append, ih, show 2*(k+1) = (2*k+1)+1 by omega,
      List.range'_1_concat, List.range'_1_concat]
    have cell : (headRun p n g r k ++ endRun r k).count a =
        [first r k].count a + (extra p n g r k).count a + [last r k].count a := by
      simp only [headRun, endRun, List.count_append, List.count_cons, List.count_nil]; omega
    have e : (extra p n g r k).count a =
        (if k=0 then (List.range' (spare n r) p).count a else 0) +
        (if k=g then [spare n r+p].count a else 0) := by
      simp only [extra, List.count_append]
      split <;> split <;> simp_all
    rw [cell,e]
    simp only [List.count_append,first,last,Nat.add_assoc]
    grind

theorem split_range (r a b : Nat) :
    List.range' r (a+b) = List.range' r a ++ List.range' (r+a) b := by
  simp

/-- A single prescribed window is a genuine permutation of exactly its positions. -/
theorem row_perm (p n g r : Nat) (hg : g ≤ n) : (row p n g r).Perm (List.range' r (span p n)) := by
  apply List.perm_iff_count.mpr
  intro a
  rw [row, List.count_append, List.count_append, count_pieces, count_own,
    if_pos (show 0<n+1 by omega), if_pos (show g<n+1 by omega)]
  have eq := congrArg (List.count a) (upto_anchors (r+step p n) (n+1))
  rw [upto, List.count_append] at eq
  have shape : List.range' r (span p n) =
      List.range' r (overlap n) ++ List.range' (spare n r) p ++
      [spare n r+p,tip p n r] ++ List.range' (r+step p n) (overlap n) := by
    rw [span,split_range r (step p n),show step p n = (overlap n+p)+2 from rfl,
      split_range r (overlap n+p) 2,split_range r (overlap n) p]
    simp [spare, tip, List.range'_succ, Nat.add_assoc]
  rw [shape]
  simp only [List.count_append,overlap] at eq ⊢
  have et : [spare n r+p,tip p n r].count a = [spare n r+p].count a + [tip p n r].count a :=
    List.count_append (l₁ := [spare n r+p]) (l₂ := [tip p n r]) ..
  omega

def clim (r width : Nat) (w : List Nat) := w.filter (fun a => decide (r ≤ a ∧ a < r+width))
def after (start : Nat) (w : List Nat) := w.filter (fun a => decide (start ≤ a))
def size (p n j : Nat) := j * step p n + overlap n

theorem size_succ (p n j : Nat) : size p n (j+1) = step p n + size p n j := by
  simp [size, Nat.add_mul, Nat.add_comm, Nat.add_left_comm]

theorem count_range (a r k : Nat) : (List.range' r k).count a =
    if r ≤ a ∧ a < r+k then 1 else 0 := by
  exact List.count_range_1'

/-- Projection onto a window and the remaining positions is exactly the merge relation. -/
theorem join_cuts {p n r : Nat} {l v w : List Nat} (hw : ∀ a ∈ w, r ≤ a) :
    Join (color p n r) l v w ↔ clim r (span p n) w = l ∧ after (r+step p n) w = v := by
  rw [join_iff_filter]
  have left : w.filter (fun a => color p n r a != .fresh) = clim r (span p n) w := by
    apply List.filter_congr; intro a ha
    have low := hw a ha
    by_cases h : a < r+step p n
    · have hi : a < r + span p n := by unfold span; omega
      simp [color,h,low,hi]
    · by_cases hi : a < r + span p n <;> simp [color,h,low,hi]
  have right : w.filter (fun a => color p n r a != .old) = after (r+step p n) w := by
    apply List.filter_congr; intro a _
    by_cases h : a < r+step p n
    · simp [color,h,show ¬r+step p n ≤ a by omega]
    · by_cases hi : a < r+span p n <;> simp [color,h,hi,show r+step p n ≤ a by omega]
  rw [left,right]

theorem packs_perm {p n g j r : Nat} {w : List Nat} (hg : g ≤ n) (h : Packs p n g j r w) :
    w.Perm (List.range' r (size p n j)) := by
  induction j generalizing r w with
  | zero =>
    change w = front p n g 0 r at h
    subst w
    simpa only [front, size, Nat.zero_mul, Nat.zero_add, overlap] using
      (show (upto (anchors r) (n+1)).Perm (List.range' r (2*(n+1))) by rw [upto_anchors])
  | succ j ih =>
    obtain ⟨v,hv,hw⟩ := h
    have pv := ih hv
    have e := join_iff_filter.mp hw
    apply List.perm_iff_count.mpr; intro a
    by_cases ho : a < r + step p n
    · have keep : (color p n r a != .fresh) = true := by simp [color,ho]
      have hc := List.count_filter (l := w) (p := fun t => color p n r t != .fresh) (a := a) keep
      rw [e.1, (row_perm p n g r hg).count_eq, count_range] at hc
      rw [← hc, count_range, size_succ]
      unfold span size; split <;> split <;> omega
    · have keep : (color p n r a != .old) = true := by
        by_cases hi : a < r+span p n <;> simp [color,ho,hi]
      have hc := List.count_filter (l := w) (p := fun t => color p n r t != .old) (a := a) keep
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

theorem packs_one {p n g r : Nat} {w : List Nat} : Packs p n g 1 r w ↔ w = row p n g r := by
  rw [packs_normal, front_step]
  simp [tails, insertions, row, anchors, block, gap, List.append_assoc]

/-- The literal mathematical predicate: a permutation of all positions with the
    specified rank order in every prescribed consecutive window. -/
def Actual (p n g j r : Nat) (w : List Nat) : Prop :=
  w.Perm (List.range' r (size p n j)) ∧
  ∀ u < j, clim (r + u * step p n) (span p n) w = row p n g (r + u * step p n)

theorem actual_iff {p n g j r : Nat} {w : List Nat} (hg : g ≤ n) (hj : 0 < j) :
    Actual p n g j r w ↔ Packs p n g j r w := by
  cases j with
  | zero => omega
  | succ k =>
    induction k generalizing r w with
    | zero =>
      rw [packs_one]
      have sz : size p n 1 = span p n := by simp [size,span]
      constructor
      · rintro ⟨hp,h⟩
        have eq := h 0 (by omega)
        simp only [Nat.zero_mul,Nat.add_zero] at eq
        have e : clim r (span p n) w = w := by
          apply List.filter_eq_self.mpr; intro a ha
          rw [sz] at hp
          simp [range_bounds (hp.mem_iff.mp ha)]
        rwa [e] at eq
      · rintro rfl
        refine ⟨sz ▸ row_perm p n g r hg, ?_⟩
        intro u hu; have : u=0 := by omega
        subst u; simp only [Nat.zero_mul,Nat.add_zero]
        apply List.filter_eq_self.mpr; intro a ha
        simp [range_bounds ((row_perm p n g r hg).mem_iff.mp ha)]
    | succ k ih =>
      have shift (u : Nat) : r + (u+1)*step p n = r+step p n + u*step p n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      constructor
      · rintro ⟨hp,hw⟩
        have base := hw 0 (by omega)
        simp only [Nat.zero_mul,Nat.add_zero] at base
        have pv := after_perm (size_succ p n (k+1) ▸ hp)
        have next : Actual p n g (k+1) (r+step p n) (after (r+step p n) w) := by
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
