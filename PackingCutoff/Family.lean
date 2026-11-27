import PackingCutoff.Spine

namespace PackingCutoff

/-
Positions are ordinary zero-based natural numbers. A rank word lists the positions
in increasing order of their assigned values (the inverse one-line permutation).
The parameter n is the last pair index, so there are n + 1 pairs.
-/
def overlap (n : Nat) := 2 * (n + 1)
def step (n : Nat) := overlap n + 2
def span (n : Nat) := step n + overlap n
def first (r i : Nat) := r + 2*i
def last (r i : Nat) := r + 2*i + 1
def spare (n r : Nat) := r + overlap n
def tip (n r : Nat) := spare n r + 1

def extra (n g r i : Nat) : List Nat := if i = g then [spare n r] else []
def headRun (n g r i : Nat) := first r i :: extra n g r i
def endRun (r i : Nat) := [last r i]
def anchors (r : Nat) := pair (first r) (last r) (fun _ => [])

def color (n r a : Nat) : Side :=
  if a < r + step n then .old else if a < r + span n then .common else .fresh

/-- The old window's actual positions in increasing rank order. -/
def row (n g r : Nat) :=
  pieces (headRun n g r) (endRun r) (anchors (r+step n)) n ++
    anchors (r+step n) n ++ [tip n r]

def gap (n g : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | j+1, r, i => extra n g r i ++ match i with
    | 0 => []
    | k+1 => first (r+step n) k :: (gap n g j (r+step n) k ++ [last (r+step n) k])

def block (n g j r : Nat) := pair (first r) (last r) (gap n g j r)
def front (n g j r : Nat) := upto (block n g j r) (n+1)

theorem front_step (n g j r : Nat) :
    front n g (j+1) r =
    pieces (headRun n g r) (endRun r) (block n g j (r+step n)) n := by
  unfold front
  have aux (i : Nat) : upto (block n g (j+1) r) (i+1) =
      pieces (headRun n g r) (endRun r) (block n g j (r+step n)) i := by
    induction i with
    | zero => simp [upto, pieces, headRun, endRun, block, pair, gap]
    | succ i ih =>
      rw [upto, ih]
      simp [pieces, headRun, endRun, block, pair, gap, List.append_assoc]
  exact aux n

theorem extra_only {n g r i a : Nat} (h : a ∈ extra n g r i) : a = spare n r := by
  simp [extra] at h
  exact h.2

theorem gap_lower {n g j r i a : Nat} (h : a ∈ gap n g j r i) : spare n r ≤ a := by
  induction j generalizing r i with
  | zero => simp [gap] at h
  | succ j ih =>
    rw [gap.eq_def] at h
    rcases List.mem_append.mp h with he | hm
    · exact Nat.le_of_eq (extra_only he).symm
    · cases i with
      | zero => simp at hm
      | succ i =>
        simp at hm
        rcases hm with h | h | h
        · subst a; unfold first step spare; omega
        · have := ih h; unfold spare step at *; omega
        · subst a; unfold last step spare; omega

theorem block_lower {n g j r i a : Nat} (h : a ∈ block n g j r i) : r ≤ a := by
  simp [block, pair] at h
  rcases h with h | h | h
  · subst a; unfold first; omega
  · have := gap_lower h; unfold spare at *; omega
  · subst a; unfold last; omega

/-- All possible tails, obtained by inserting the oldest private top in one slot. -/
def tails (n g : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | j+1, r => (tails n g j (r+step n)).flatMap fun t =>
    (insertions (tip n r) t).map (block n g j (r+step n) n ++ ·)

theorem tail_lower {n g j r a : Nat} {t : List Nat} (ht : t ∈ tails n g j r)
    (ha : a ∈ t) : spare n r ≤ a := by
  induction j generalizing r t with
  | zero => simp_all [tails]
  | succ j ih =>
    simp only [tails, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨u, hu, v, hv, rfl⟩ := ht
    rcases List.mem_append.mp ha with hb | hin
    · have := block_lower hb; unfold spare step at *; omega
    · obtain ⟨p,q,rfl,rfl⟩ := mem_insertions_iff.mp hv
      simp only [List.mem_append, List.mem_cons] at hin
      rcases hin with hp | rfl | hq
      · have := ih hu (List.mem_append_left _ hp); unfold spare step at *; omega
      · unfold tip; omega
      · have := ih hu (List.mem_append_right _ hq); unfold spare step at *; omega

/-- Recursive restriction to the old window and to the remaining windows. -/
def Packs (n g : Nat) : Nat → Nat → List Nat → Prop
  | 0, r, w => w = front n g 0 r
  | j+1, r, w => ∃ v, Packs n g j (r+step n) v ∧ Join (color n r) (row n g r) v w

theorem color_fresh {n r a : Nat} (h : spare n (r+step n) ≤ a) : color n r a = .fresh := by
  unfold spare at h
  simp only [color, span, if_neg (show ¬a < r + step n by omega),
    if_neg (show ¬a < r + (step n + overlap n) by omega)]

theorem extend_iff {n g j r : Nat} {t w : List Nat} (ht : t ∈ tails n g j (r+step n)) :
    Join (color n r) (row n g r) (front n g j (r+step n) ++ t) w ↔
      ∃ u ∈ insertions (tip n r) t, w = front n g (j+1) r ++ (block n g j (r+step n) n ++ u) := by
  have hH (i : Nat) (hi : i ≤ n) (a : Nat) (ha : a ∈ headRun n g r i) :
      color n r a = .old := by
    rcases List.mem_cons.mp ha with rfl | h
    · simp [color, first, step, overlap]; omega
    · rw [extra_only h]; simp [color, spare, step]
  have hC (i : Nat) (hi : i ≤ n) (a : Nat) (ha : a ∈ endRun r i) :
      color n r a = .old := by
    simp [endRun] at ha; subst a; simp [color, last, step, overlap]; omega
  have hX (i : Nat) (hi : i ≤ n) : color n r (first (r+step n) i) = .common := by
    unfold color first span overlap; rw [if_neg (by omega), if_pos (by omega)]
  have hY (i : Nat) (hi : i ≤ n) : color n r (last (r+step n) i) = .common := by
    unfold color last span overlap; rw [if_neg (by omega), if_pos (by omega)]
  have hG (i : Nat) (_ : i ≤ n) (a : Nat) (ha : a ∈ gap n g j (r+step n) i) :
      color n r a = .fresh := by
    exact color_fresh (gap_lower ha)
  have hs := stripSpine (color n r) (headRun n g r) (endRun r) (first (r+step n))
    (last (r+step n)) (gap n g j (r+step n)) n hH hC hX hY hG [] [tip n r] t (by simp)
  have htip : color n r (tip n r) = .old := by simp [color, tip, spare, step]; omega
  have hf (a : Nat) (ha : a ∈ t) : color n r a = .fresh := by
    exact color_fresh (tail_lower ht ha)
  have heq : Join (color n r) (row n g r) (front n g j (r+step n) ++ t) =
      Pre (front n g (j+1) r ++ block n g j (r+step n) n) (Join (color n r) [tip n r] t) := by
    rw [front_step]
    simpa only [row, front, anchors, block, List.append_nil] using hs
  rw [heq]
  constructor
  · rintro ⟨u, rfl, hu⟩
    exact ⟨u, (join_tip htip hf).mp hu, List.append_assoc ..⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (List.append_assoc ..).symm, (join_tip htip hf).mpr hu⟩

theorem packs_normal {n g j r : Nat} {w : List Nat} :
    Packs n g j r w ↔ ∃ t ∈ tails n g j r, w = front n g j r ++ t := by
  induction j generalizing r w with
  | zero => simp [Packs, tails]
  | succ j ih =>
    constructor
    · rintro ⟨v,hv,hw⟩
      obtain ⟨t,ht,rfl⟩ := ih.mp hv
      obtain ⟨u,hu,h⟩ := (extend_iff ht).mp hw
      exact ⟨_, List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨u,hu,rfl⟩⟩,h⟩
    · rintro ⟨_, ht, rfl⟩
      simp only [tails, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨t,ht',u,hu,rfl⟩ := ht
      exact ⟨_, ih.mpr ⟨t,ht',rfl⟩, (extend_iff ht').mpr ⟨u,hu,rfl⟩⟩

end PackingCutoff
