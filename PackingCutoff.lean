import PackingCutoff.Counts

/-!
# No universal cutoff for consecutive permutation packing counts

`packingCount K m j p` enumerates genuine permutations and checks each prescribed
window. The list `p` is the inverse one-line permutation (positions in rank order).
All the statements below are about that literal count.
-/

namespace PackingCutoff

/-- Positive overlap, a genuine pattern of length K, and at least one two-window packing. -/
def Admissible (K m : Nat) (p : List Nat) : Prop :=
  0 < m ∧ m < K ∧ p.Perm (List.range' 0 K) ∧ 0 < packingCount K m 2 p

theorem family_admissible (p n g : Nat) (hg : g ≤ n) :
    Admissible (span p n) (overlap n) (row p n g 0) := by
  refine ⟨by unfold overlap; omega, by unfold span step overlap; omega, row_perm p n g 0 hg, ?_⟩
  rw [actual_count hg (by decide), number_before p n g 2 (by omega)]
  decide

/-- Any amount of padding is allowed. Taking padding zero gives the length 4d+2
family, and choosing the remainder modulo four covers every length K ≥ 10. -/
theorem arbitrary_delay (d padding : Nat) (hd : 2 ≤ d) :
    let K := 4*d + 2 + padding
    let m := 2*d
    ∃ A B : List Nat, Admissible K m A ∧ Admissible K m B ∧
      (∀ j, 0 < j → j ≤ d →
        packingCount K m j A = (factorial j)^2 ∧ packingCount K m j B = (factorial j)^2) ∧
      packingCount K m (d+1) A = (factorial (d+1))^2 ∧
      packingCount K m (d+1) B = (factorial (d+1))^2 + (factorial d)^2 ∧
      (∀ j, d < j → packingCount K m j A < packingCount K m j B) := by
  dsimp only
  obtain ⟨n,hn,rfl⟩ : ∃ n, 0<n ∧ d=n+1 := ⟨d-1, by omega, by omega⟩
  have keq : 4*(n+1)+2+padding = span padding n := by unfold span step overlap; omega
  rw [keq, show 2*(n+1) = overlap n from rfl]
  refine ⟨row padding n 0 0, row padding n 1 0, family_admissible padding n 0 (by omega),
    family_admissible padding n 1 (by omega), ?_, ?_, ?_, ?_⟩
  · intro j hj hd'
    rw [actual_count (by omega) hj, actual_count (by omega) hj,
      number_before padding n 0 j (by omega), number_before padding n 1 j (by omega)]
    trivial
  · rw [actual_count (by omega) (by omega), number_before padding n 0 (n+2) (by omega)]
  · rw [actual_count (by omega) (by omega), number_split padding n hn]
  · intro j hj
    obtain ⟨k,rfl⟩ : ∃ k, j = n+2+k := ⟨j-(n+2),by omega⟩
    rw [actual_count (by omega) (by omega),actual_count (by omega) (by omega)]
    exact number_after padding n k hn

/-- A test at fixed length K may compare different admissible overlaps. -/
def CutoffAt (K h : Nat) : Prop :=
  ∀ m₁ m₂ A B, Admissible K m₁ A → Admissible K m₂ B →
    (∀ j, 0 < j → j ≤ h → packingCount K m₁ j A = packingCount K m₂ j B) →
    ∀ j, 0 < j → packingCount K m₁ j A = packingCount K m₂ j B

theorem length_dependent_lower_bound (K h : Nat) (hK : 10 ≤ K) (cut : CutoffAt K h) :
    (K-2)/4 + 1 ≤ h := by
  let d := (K-2)/4
  let p := (K-2)%4
  have hd : 2 ≤ d := by unfold d; omega
  have hk : 4*d+2+p = K := by unfold d p; omega
  have pair := arbitrary_delay d p hd
  dsimp only at pair
  rw [hk] at pair
  obtain ⟨A,B,hA,hB,early,_,_,later⟩ := pair
  by_cases hh : d+1 ≤ h
  · exact hh
  · have all := cut _ _ A B hA hB (fun j hj htest =>
      ((early j hj (by omega)).1).trans ((early j hj (by omega)).2).symm)
    have e := all (d+1) (by omega)
    have lt := later (d+1) (by omega)
    omega

/-- No fixed number of initial terms works, even when both patterns have the same length. -/
theorem no_universal_cutoff : ¬ ∃ h, ∀ K, CutoffAt K h := by
  rintro ⟨h,all⟩
  have bound := length_dependent_lower_bound (4*(h+2)+2) h (by omega) (all _)
  omega

end PackingCutoff
