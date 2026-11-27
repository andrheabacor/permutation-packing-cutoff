import PackingCutoff.Merge

namespace PackingCutoff

variable {α : Type}

/-- Concatenate the pieces with indices strictly less than n. -/
def upto (f : Nat → List α) : Nat → List α
  | 0 => []
  | n+1 => upto f n ++ f n

/-- Prefix of the older row, with each preceding shared pair expanded by B. -/
def pieces (H C B : Nat → List α) : Nat → List α
  | 0 => H 0 ++ C 0
  | n+1 => pieces H C B n ++ H (n+1) ++ B n ++ C (n+1)

def pair (X Y : Nat → α) (G : Nat → List α) (i : Nat) : List α :=
  X i :: (G i ++ [Y i])

/-- Peel off the forced part of a merge, through its final shared pair. -/
theorem stripSpine (s : α → Side) (H C : Nat → List α) (X Y : Nat → α)
    (G : Nat → List α) (n : Nat)
    (hH : ∀ i ≤ n, ∀ a ∈ H i, s a = .old) (hC : ∀ i ≤ n, ∀ a ∈ C i, s a = .old)
    (hX : ∀ i ≤ n, s (X i) = .common) (hY : ∀ i ≤ n, s (Y i) = .common)
    (hG : ∀ i ≤ n, ∀ a ∈ G i, s a = .fresh)
    (extra l r : List α) (he : ∀ a ∈ extra, s a = .old) :
    Join s (pieces H C (pair X Y (fun _ => [])) n ++ extra ++ pair X Y (fun _ => []) n ++ l)
      (upto (pair X Y G) (n+1) ++ r) =
    Pre (pieces H C (pair X Y G) n ++ extra ++ pair X Y G n) (Join s l r) := by
  induction n generalizing extra l r with
  | zero =>
    have hs : ∀ a ∈ H 0 ++ C 0 ++ extra, s a = .old := by
      intro a ha; simp only [List.mem_append] at ha
      rcases ha with (hh | hc) | he'
      · exact hH _ (by omega) _ hh
      · exact hC _ (by omega) _ hc
      · exact he _ he'
    simpa [pieces, upto, pair, List.append_assoc] using
      (stripPair (l := l) (r := r) _ (G 0) hs (hG 0 (by omega)) (hX 0 (by omega)) (hY 0 (by omega)))
  | succ n ih =>
    have h₁ := ih (fun i hi => hH i (by omega)) (fun i hi => hC i (by omega))
      (fun i hi => hX i (by omega)) (fun i hi => hY i (by omega)) (fun i hi => hG i (by omega))
      (H (n+1)) (C (n+1) ++ extra ++ pair X Y (fun _ => []) (n+1) ++ l)
      (pair X Y G (n+1) ++ r) (hH _ (by omega))
    have hs : ∀ a ∈ C (n+1) ++ extra, s a = .old := by
      intro a ha; rcases List.mem_append.mp ha with hc | hh
      · exact hC _ (by omega) _ hc
      · exact he _ hh
    have h₂ := stripPair (l := l) (r := r) _ (G (n+1)) hs (hG _ (by omega))
      (hX (n+1) (by omega)) (hY (n+1) (by omega))
    simp only [List.append_assoc] at h₂
    simp only [pair, List.append_assoc, List.nil_append, List.cons_append] at h₁
    rw [h₂, pre_pre] at h₁
    simpa only [pieces, upto, pair, List.append_assoc, List.nil_append, List.cons_append] using h₁

end PackingCutoff
