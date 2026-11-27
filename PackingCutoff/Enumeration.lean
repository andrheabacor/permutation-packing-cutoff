import PackingCutoff.Positions

namespace PackingCutoff

theorem nodup_injective_map {α β : Type} (f : α → β)
    (inj : ∀ {x y}, f x = f y → x = y) {l : List α} (hl : l.Nodup) :
    (l.map f).Nodup := List.pairwise_map.mpr (hl.imp fun h e => h (inj e))

theorem nodup_bind {α β : Type} {l : List α} {f : α → List β} (hl : l.Nodup)
    (hi : ∀ x ∈ l, (f x).Nodup)
    (hd : ∀ x ∈ l, ∀ y ∈ l, ∀ v ∈ f x, v ∈ f y → x = y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hi a (by simp), ih ht (fun x h => hi x (by simp [h]))
      (fun x hx y hy => hd x (by simp [hx]) y (by simp [hy])), ?_⟩
    intro v hv w hw eq
    obtain ⟨y,hy,hw⟩ := List.mem_flatMap.mp hw
    subst w
    have e := hd a (by simp) y (by simp [hy]) v hv hw
    exact hne (e ▸ hy)

theorem length_insertions {α : Type} (x : α) (t : List α) :
    (insertions x t).length = t.length+1 := by
  induction t <;> simp [insertions, *]

theorem length_inserted {α : Type} {x : α} {t u : List α} (h : u ∈ insertions x t) :
    u.length = t.length+1 := by
  obtain ⟨a,b,rfl,rfl⟩ := mem_insertions_iff.mp h
  simp; omega

theorem nodup_insertions {α : Type} {x : α} {t : List α} (hx : x ∉ t) :
    (insertions x t).Nodup := by
  induction t with
  | nil => simp [insertions]
  | cons y t ih =>
    have hxy : x ≠ y := fun e => hx (by simp [e])
    simp only [insertions, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_injective_map (y :: ·) (fun e => (List.cons.inj e).2) (ih (fun h => hx (by simp [h])))⟩
    rintro ⟨v,_,e⟩
    exact hxy (List.cons.inj e).1.symm

theorem delete_inserted {x : Nat} {t u : List Nat} (hx : x ∉ t) (h : u ∈ insertions x t) :
    u.filter (· != x) = t := by
  obtain ⟨a,b,rfl,rfl⟩ := mem_insertions_iff.mp h
  have clean (c : List Nat) (hc : x ∉ c) : c.filter (· != x) = c := by
    apply List.filter_eq_self.mpr; intro v hv
    have : v ≠ x := fun e => hc (e ▸ hv)
    simp [this]
  simp only [List.mem_append, not_or] at hx
  simp [clean a hx.1, clean b hx.2]

/-- A reference enumeration of all permutations, independent of the packing construction. -/
def permutations : List Nat → List (List Nat)
  | [] => [[]]
  | x :: t => (permutations t).flatMap (insertions x)

theorem mem_permutations {u t : List Nat} : u ∈ permutations t ↔ u.Perm t := by
  induction t generalizing u with
  | nil => simp [permutations]
  | cons x t ih =>
    simp only [permutations, List.mem_flatMap, ih, mem_insertions_iff]
    constructor
    · rintro ⟨_,ht,a,b,rfl,rfl⟩
      exact List.perm_middle.trans (ht.cons x)
    · intro h
      have hx : x ∈ u := h.mem_iff.mpr (by simp)
      obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
      exact ⟨a++b,(List.perm_middle.symm.trans h).cons_inv,a,b,rfl,rfl⟩

theorem nodup_permutations {l : List Nat} (h : l.Nodup) : (permutations l).Nodup := by
  induction l with
  | nil => simp [permutations]
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    have clean (v : List Nat) (hv : v ∈ permutations t) : x ∉ v :=
      fun hm => hx ((mem_permutations.mp hv).mem_iff.mp hm)
    apply nodup_bind (ih ht)
    · intro v hv; exact nodup_insertions (clean v hv)
    · intro u hu v hv z h₁ h₂
      exact (delete_inserted (clean u hu) h₁).symm.trans (delete_inserted (clean v hv) h₂)

theorem nodup_tails (p n g j r : Nat) : (tails p n g j r).Nodup := by
  induction j generalizing r with
  | zero => simp [tails]
  | succ j ih =>
    have clean (t : List Nat) (ht : t ∈ tails p n g j (r+step p n)) : tip p n r ∉ t := by
      intro h; have := tail_lower ht h; unfold tip spare step at *; omega
    apply nodup_bind (ih (r+step p n))
    · intro t ht
      apply nodup_injective_map _ (fun e => List.append_cancel_left e)
      exact nodup_insertions (clean t ht)
    · intro u hu v hv z h₁ h₂
      obtain ⟨u',hu',rfl⟩ := List.mem_map.mp h₁
      obtain ⟨v',hv',e⟩ := List.mem_map.mp h₂
      have := List.append_cancel_left e; subst v'
      exact (delete_inserted (clean u hu) hu').symm.trans (delete_inserted (clean v hv) hv')

theorem map_pieces {α β : Type} (f : α → β) (H C B : Nat → List α) (k : Nat) :
    (pieces H C B k).map f =
    pieces (fun i => (H i).map f) (fun i => (C i).map f) (fun i => (B i).map f) k := by
  induction k <;> simp [pieces, *]

/-- Each later window uses exactly a translated copy of the same rank permutation. -/
theorem row_shift (p n g r b : Nat) : (row p n g r).map (b+·) = row p n g (b+r) := by
  have hx (i : Nat) : (extra p n g r i).map (b+·) = extra p n g (b+r) i := by
    simp only [extra, List.map_append]
    split <;> split <;> simp_all [spare,List.map_add_range',Nat.add_assoc]
  simp [row, map_pieces, headRun, endRun, anchors, pair, first, last, tip, spare, hx, Nat.add_assoc]
  congr 1 <;> funext i <;> simp [headRun, endRun, pair, first, last, Nat.add_assoc]

/-- Literal permutation packing count. p is the pattern's inverse one-line word.
The test is precisely the equality of restricted rank orders at each prescribed window. -/
def rawOrders (K m j : Nat) (p : List Nat) : List (List Nat) :=
  (permutations (List.range' 0 (j*(K-m)+m))).filter fun w =>
    (List.range j).all fun u => clim (u*(K-m)) K w == p.map (u*(K-m)+·)

def packingCount (K m j : Nat) (p : List Nat) := (rawOrders K m j p).length

theorem mem_raw {p n g j : Nat} {w : List Nat} :
    w ∈ rawOrders (span p n) (overlap n) j (row p n g 0) ↔ Actual p n g j 0 w := by
  have stride : span p n - overlap n = step p n := by simp [span]
  simp [rawOrders, Actual, size, stride, mem_permutations, row_shift]

theorem count_eq_tails {p n g j : Nat} (hg : g ≤ n) (hj : 0 < j) :
    packingCount (span p n) (overlap n) j (row p n g 0) = (tails p n g j 0).length := by
  let f := fun t : List Nat => front p n g j 0 ++ t
  let raw := rawOrders (span p n) (overlap n) j (row p n g 0)
  let out := (tails p n g j 0).map f
  have hd₁ : raw.Nodup := (nodup_permutations (List.nodup_range' _ (by decide))).filter _
  have hd₂ : out.Nodup := nodup_injective_map _ (fun e => List.append_cancel_left e) (nodup_tails ..)
  have eq (w : List Nat) : w ∈ raw ↔ w ∈ out := by
    simp only [raw, out, mem_raw, actual_iff hg hj, packs_normal, List.mem_map, f]
    constructor <;> rintro ⟨t,ht,h⟩ <;> exact ⟨t,ht,h.symm⟩
  have p : raw.Perm out := List.perm_iff_count.mpr fun w => by simp only [hd₁.count, hd₂.count, eq w]
  simpa [packingCount,raw,out] using p.length_eq

end PackingCutoff
