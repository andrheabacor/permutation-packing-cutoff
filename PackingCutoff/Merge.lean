import Std

namespace PackingCutoff

inductive Side | old | common | fresh deriving DecidableEq, Repr

/-- Merge two rank orders, identifying precisely their common positions. -/
inductive Join {α : Type} (s : α → Side) : List α → List α → List α → Prop
  | nil : Join s [] [] []
  | old : s x = .old → Join s l r w → Join s (x :: l) r (x :: w)
  | fresh : s x = .fresh → Join s l r w → Join s l (x :: r) (x :: w)
  | common : s x = .common → Join s l r w → Join s (x :: l) (x :: r) (x :: w)

variable {α : Type} {s : α → Side} {x y : α} {l r w : List α}

theorem join_iff_filter :
    Join s l r w ↔ w.filter (fun a => s a != .fresh) = l ∧
      w.filter (fun a => s a != .old) = r := by
  constructor
  · intro h
    induction h with
    | nil => simp
    | old h _ ih => simp [h, ih.1, ih.2]
    | fresh h _ ih => simp [h, ih.1, ih.2]
    | common h _ ih => simp [h, ih.1, ih.2]
  · rintro ⟨rfl, rfl⟩
    induction w with
    | nil => exact .nil
    | cons a w ih =>
      cases h : s a with
      | old => simpa [List.filter_cons, h] using Join.old h ih
      | fresh => simpa [List.filter_cons, h] using Join.fresh h ih
      | common => simpa [List.filter_cons, h] using Join.common h ih

/-- Prefixing a fixed word to each possible remainder. -/
def Pre (a : List α) (P : List α → Prop) (w : List α) : Prop :=
  ∃ u, w = a ++ u ∧ P u

@[simp] theorem pre_nil (P : List α → Prop) : Pre [] P = P := by
  funext w; apply propext; simp [Pre]

theorem pre_pre (a b : List α) (P : List α → Prop) :
    Pre a (Pre b P) = Pre (a ++ b) P := by
  funext w; apply propext
  constructor
  · rintro ⟨_, rfl, u, rfl, hu⟩
    exact ⟨u, (List.append_assoc ..).symm, hu⟩
  · rintro ⟨u, rfl, hu⟩
    exact ⟨b ++ u, List.append_assoc .., u, rfl, hu⟩

theorem forceOld (hx : s x = .old) (hy : s y = .common) :
    Join s (x :: l) (y :: r) = Pre [x] (Join s l (y :: r)) := by
  funext w; apply propext
  constructor
  · intro h; cases h with
    | old _ t => exact ⟨_, rfl, t⟩
    | fresh h _ => simp_all
    | common h _ => simp_all
  · rintro ⟨_, rfl, t⟩; exact .old hx t

theorem forceFresh (hx : s x = .fresh) (hy : s y = .common) :
    Join s (y :: l) (x :: r) = Pre [x] (Join s (y :: l) r) := by
  funext w; apply propext
  constructor
  · intro h; cases h with
    | fresh _ t => exact ⟨_, rfl, t⟩
    | old h _ => simp_all
    | common h _ => simp_all
  · rintro ⟨_, rfl, t⟩; exact .fresh hx t

theorem forceCommon (hx : s x = .common) :
    Join s (x :: l) (x :: r) = Pre [x] (Join s l r) := by
  funext w; apply propext
  constructor
  · intro h; cases h with
    | common _ t => exact ⟨_, rfl, t⟩
    | old h _ => simp_all
    | fresh h _ => simp_all
  · rintro ⟨_, rfl, t⟩; exact .common hx t

theorem forceOldRun (a : List α) (ha : ∀ x ∈ a, s x = .old) (hy : s y = .common) :
    Join s (a ++ l) (y :: r) = Pre a (Join s l (y :: r)) := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.cons_append]
    rw [forceOld (ha x (by simp)) hy, ih (by intro z hz; exact ha z (by simp [hz])), pre_pre]
    rfl

theorem forceFreshRun (a : List α) (ha : ∀ x ∈ a, s x = .fresh) (hy : s y = .common) :
    Join s (y :: l) (a ++ r) = Pre a (Join s (y :: l) r) := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.cons_append]
    rw [forceFresh (ha x (by simp)) hy, ih (by intro z hz; exact ha z (by simp [hz])), pre_pre]
    rfl

/-- An old run followed by two shared endpoints enclosing only fresh positions. -/
theorem stripPair (a g : List α) (ha : ∀ t ∈ a, s t = .old)
    (hg : ∀ t ∈ g, s t = .fresh) (hx : s x = .common) (hy : s y = .common) :
    Join s (a ++ x :: y :: l) (x :: (g ++ y :: r)) =
      Pre (a ++ x :: (g ++ [y])) (Join s l r) := by
  rw [forceOldRun _ ha hx, forceCommon hx, forceFreshRun _ hg hy, forceCommon hy]
  simp [pre_pre]

def insertions (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: t => (x :: y :: t) :: (insertions x t).map (y :: ·)

theorem mem_insertions_iff : w ∈ insertions x r ↔
    ∃ a b, r = a ++ b ∧ w = a ++ x :: b := by
  induction r generalizing w with
  | nil =>
    simp only [insertions, List.mem_singleton, List.nil_eq_append_iff]
    constructor
    · rintro rfl; exact ⟨[], [], ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, _, ⟨rfl,rfl⟩, rfl⟩; rfl
  | cons y t ih =>
    constructor
    · simp only [insertions, List.mem_cons, List.mem_map]
      rintro (rfl | ⟨_, h, rfl⟩)
      · exact ⟨[], _, rfl, rfl⟩
      · obtain ⟨a,b,rfl,rfl⟩ := ih.mp h
        exact ⟨y :: a, b, rfl, rfl⟩
    · rintro ⟨a,b,h,rfl⟩
      cases a with
      | nil => simp_all [insertions]
      | cons z a =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [insertions, List.mem_cons, List.mem_map]
        exact Or.inr ⟨_, ih.mpr ⟨a,b,rfl,rfl⟩, rfl⟩

theorem join_tip (hx : s x = .old) (hr : ∀ a ∈ r, s a = .fresh) :
    Join s [x] r w ↔ w ∈ insertions x r := by
  rw [mem_insertions_iff]
  constructor
  · intro h
    induction w generalizing r with
    | nil => cases h
    | cons y w ih =>
      cases h with
      | old _ tail =>
        have e := join_iff_filter.mp tail
        have eq : w = r := by
          have empty := List.filter_eq_nil_iff.mp e.1
          have keep : ∀ a ∈ w, (s a != Side.old) = true := by
            intro a ha
            have z := empty a ha
            cases hh : s a <;> simp_all
          simpa [List.filter_eq_self.mpr keep] using e.2
        exact ⟨[], r, rfl, by simp [eq]⟩
      | fresh _ tail =>
        obtain ⟨a,b,rfl,rfl⟩ := ih (by intro t ht; exact hr t (by simp [ht])) tail
        exact ⟨_ :: a, b, rfl, rfl⟩
      | common h _ => simp_all
  · rintro ⟨a,b,rfl,rfl⟩
    apply join_iff_filter.mpr
    have aa : ∀ v ∈ a, s v = .fresh := by intro v hv; exact hr v (by simp [hv])
    have bb : ∀ v ∈ b, s v = .fresh := by intro v hv; exact hr v (by simp [hv])
    have only (u : List α) (hu : ∀ v ∈ u, s v = .fresh) :
        u.filter (fun v => s v != Side.fresh) = [] ∧
        u.filter (fun v => s v != Side.old) = u := by
      constructor
      · apply List.filter_eq_nil_iff.mpr; intro v hv; simp [hu v hv]
      · apply List.filter_eq_self.mpr; intro v hv; simp [hu v hv]
    simp [hx, (only a aa).1, (only a aa).2, (only b bb).1, (only b bb).2]

end PackingCutoff
