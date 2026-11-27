import PackingCutoff.Enumeration

namespace PackingCutoff

/-- Length inside an indexed pair after j further windows. -/
def gapSize (p g : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => p + (if 0=g then 1 else 0)
  | j+1, i+1 => (if i+1=g then 1 else 0) + 2 + gapSize p g j i

def tailSize (p n g : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => tailSize p n g j + 3 + gapSize p g j n

def number (p n g : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => number p n g j * (tailSize p n g j + 1)

theorem extra_length (p n g r i : Nat) :
    (extra p n g r i).length = (if i=0 then p else 0) + (if i=g then 1 else 0) := by
  simp only [extra,List.length_append]
  split <;> split <;> simp_all

theorem gap_length (p n g j r i : Nat) : (gap p n g j r i).length = gapSize p g j i := by
  induction j generalizing r i with
  | zero => rfl
  | succ j ih =>
    cases i with
    | zero => simp [gap, gapSize, extra_length]
    | succ i =>
      simp [gap,gapSize,extra_length,ih]
      omega

theorem block_length (p n g j r i : Nat) :
    (block p n g j r i).length = 2 + gapSize p g j i := by
  simp [block,pair,gap_length]; omega

theorem tail_length {p n g j r : Nat} {t : List Nat} (h : t ∈ tails p n g j r) :
    t.length = tailSize p n g j := by
  induction j generalizing r t with
  | zero => simp_all [tails,tailSize]
  | succ j ih =>
    simp only [tails,List.mem_flatMap,List.mem_map] at h
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    rw [List.length_append,block_length,length_inserted hv,ih hu,tailSize]
    omega

theorem flat_length {α β : Type} {f : α → List β} (l : List α) (k : Nat)
    (h : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length*k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [h a (by simp),ih (fun a ha => h a (by simp [ha])),Nat.add_mul,Nat.one_mul]
    omega

theorem tails_count (p n g j r : Nat) : (tails p n g j r).length = number p n g j := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [tails, flat_length _ (tailSize p n g j + 1), ih, number]
    intro t ht; simp [length_insertions,tail_length ht]

theorem actual_count {p n g j : Nat} (hg : g ≤ n) (hj : 0 < j) :
    packingCount (span p n) (overlap n) j (row p n g 0) = number p n g j :=
  (count_eq_tails hg hj).trans (tails_count ..)

def factorial : Nat → Nat
  | 0 => 1
  | j+1 => factorial j * (j+1)

theorem factorial_pos (j : Nat) : 0 < factorial j := by
  induction j with
  | zero => decide
  | succ j ih => exact Nat.mul_pos ih (by omega)

theorem gap_before (p g j i : Nat) (h : g+j ≤ i) : gapSize p g j i = 2*j := by
  induction j generalizing i with
  | zero => simp [gapSize]
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [gapSize,if_neg (by omega),ih i (by omega)]
      omega

theorem gap_hit (p n : Nat) (hn : 0<n) : gapSize p 1 n n = 2*n+1 := by
  cases n with
  | zero => omega
  | succ k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [gapSize,if_neg (by omega),ih (by omega)]
      omega

theorem gap_after (p n j : Nat) (hn : 0<n) (hj : n<j) : gapSize p 1 j n = gapSize p 0 j n := by
  cases n with
  | zero => omega
  | succ k =>
    induction k generalizing j with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero => omega
        | succ j => simp [gapSize]; omega
    | succ k ih =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [gapSize, show k+1+1≠1 by omega, show k+1+1≠0 by omega, if_false]
        rw [ih j (by omega) (by omega)]

theorem tail_before (p n g j : Nat) (h : g+j ≤ n+1) : tailSize p n g j = j*(j+2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tailSize,ih (by omega),gap_before p g j n (by omega)]
    simp [Nat.add_mul,Nat.mul_add]
    omega

theorem plus_one_square (j : Nat) : j*(j+2)+1 = (j+1)*(j+1) := by
  simp [Nat.add_mul,Nat.mul_add]; omega

theorem number_before (p n g j : Nat) (h : g+j ≤ n+2) : number p n g j = (factorial j)^2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [number,ih (by omega),tail_before p n g j (by omega),plus_one_square,factorial]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl

theorem tails_differ (p n k : Nat) (hn : 0<n) :
    tailSize p n 1 (n+1+k) = tailSize p n 0 (n+1+k) + 1 := by
  induction k with
  | zero =>
    simp only [tailSize]
    rw [tail_before p n 1 n (by omega),tail_before p n 0 n (by omega),gap_hit p n hn,
      gap_before p 0 n n (by omega)]
    omega
  | succ k ih =>
    rw [show n+1+(k+1) = (n+1+k)+1 by omega,tailSize,tailSize,ih,gap_after p n _ hn (by omega)]
    omega

theorem number_split (p n : Nat) (hn : 0<n) :
    number p n 1 (n+2) = (factorial (n+2))^2 + (factorial (n+1))^2 := by
  have h := tails_differ p n 0 hn
  simp only [Nat.add_zero] at h
  have a := number_before p n 0 (n+2) (by omega)
  rw [number,number_before p n 0 (n+1) (by omega)] at a
  rw [number,number_before p n 1 (n+1) (by omega),h,← a,Nat.mul_add]
  omega

theorem number_after (p n k : Nat) (hn : 0<n) : number p n 0 (n+2+k) < number p n 1 (n+2+k) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    rw [number_before p n 0 (n+2) (by omega),number_split p n hn]
    have pos := Nat.mul_pos (factorial_pos (n+1)) (factorial_pos (n+1))
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; omega
  | succ k ih =>
    rw [show n+2+(k+1) = (n+2+k)+1 by omega,number,number]
    have h := tails_differ p n (k+1) hn
    rw [show n+1+(k+1)=n+2+k by omega] at h
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (Nat.zero_lt_succ (tailSize p n 0 (n+2+k))))
      (Nat.mul_le_mul_left _ (by omega))

end PackingCutoff
