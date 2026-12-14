import SaganShellability.AtomCovers
import SaganShellability.PartitionRanks
import SaganShellability.Shelling

namespace SaganSundaram

theorem exists_bounded_key {α β : Type*} [Finite α] [Finite β] [LinearOrder β]
    (label : α → β) :
    ∃ (key : α → ℕ) (bound : ℕ), Function.Injective key ∧ (∀ x, key x < bound) ∧
      (∀ {x y}, label x < label y → key x < key y) ∧
      (∀ {x y}, key x < key y → label x ≤ label y) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let idx := Fintype.equivFin α
  let rank := (Fintype.orderIsoFinOfCardEq β rfl).symm
  let size := Fintype.card α
  let key (x : α) := (rank (label x)).val * size + (idx x).val
  have rank_gap {x y : α} (h : label x < label y) :
      (rank (label x)).val * size + size ≤ (rank (label y)).val * size := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right size (rank.strictMono h)
  have ordered {x y : α} (h : label x < label y) : key x < key y := by
    have hi : (idx x).val < size := (idx x).isLt
    have hg := rank_gap h
    dsimp [key]
    omega
  refine ⟨key, Fintype.card β * size, ?_, ?_, ordered, ?_⟩
  · intro x y heq
    have he : label x = label y := by
      rcases lt_trichotomy (label x) (label y) with h | h | h
      · exact ((ordered h).ne heq).elim
      · exact h
      · exact ((ordered h).ne heq.symm).elim
    apply idx.injective
    apply Fin.ext
    dsimp [key] at heq
    rw [he] at heq
    omega
  · intro x
    have hi : (idx x).val < size := (idx x).isLt
    have hr := Nat.mul_le_mul_right size (Nat.succ_le_of_lt (rank (label x)).isLt)
    rw [Nat.succ_mul] at hr
    dsimp [key]
    omega
  · intro x y h
    exact le_of_not_gt (fun hy => (ordered hy).asymm h)

theorem atomLabel_injective {d n : ℕ} {a b : Partition d n}
    (ha : a.val.length = n) (hb : b.val.length = n) (h : atomLabel a ha = atomLabel b hb) :
    a = b := by
  apply Subtype.ext
  apply List.ext_get (ha.trans hb.symm)
  intro i hiA hiB
  let j : Fin n := ⟨i, ha ▸ hiA⟩
  change a.val.get (Fin.cast ha.symm j) = b.val.get (Fin.cast hb.symm j)
  rw [atomLabel_singleton a ha, atomLabel_singleton b hb, h]

noncomputable def partitionLabel {d n : ℕ} (p : SaganSundaram66Poset d n) :
    Lex (Fin n → Fin n) := open Classical in
  match p with
  | none => toLex id
  | some p => if h : p.val.length = n then toLex (atomLabel p h) else toLex id

theorem partitionLabel_atom {d n : ℕ} (p : Partition d n) (hp : p.val.length = n) :
    partitionLabel (some p) = toLex (atomLabel p hp) := by
  simp [partitionLabel, hp]

theorem path_some {d m : ℕ} {hd : 0 < d} {f : ℕ → SaganSundaram66Poset d (d*m+1)}
    (hf : (partitionBounds d m hd).Path f) {i : ℕ} (hi : 0 < i)
    (hiEnd : i ≤ (partitionBounds d m hd).height) : ∃ p, f i = some p := by
  cases h : f i with
  | none =>
    have hr := hf.rank_eq hiEnd
    rw [h] at hr
    exact ((Nat.ne_of_gt hi) hr.symm).elim
  | some p => exact ⟨p, rfl⟩

theorem partition_shellable {d m : ℕ} (hd : 0 < d) : saganSundaram66Shellable d (d*m+1) := by
  classical
  let r := partitionBounds d m hd
  obtain ⟨key, bound, hKey, hBound, hOrder, hReflect⟩ :=
    exists_bounded_key (partitionLabel (d := d) (n := d*m+1))
  have hs : r.Shellable := by
    apply r.shellable_of_common_covers hKey hBound
    intro a b i t hDiff hit ht hAt
    obtain ⟨hi, hiEnd, hBefore, hNe, hEarlier⟩ := hDiff
    obtain ⟨p, hp⟩ := path_some a.property hi hiEnd.le
    obtain ⟨q, hq⟩ := path_some b.property hi hiEnd.le
    obtain ⟨y, hy⟩ := path_some b.property (hi.trans hit) ht
    have hpy : (some p : SaganSundaram66Poset d (d*m+1)) ≤ some y := by
      rw [← hp, ← hy, ← hAt]
      exact a.property.monotoneOn hit.le ht
    have hqy : (some q : SaganSundaram66Poset d (d*m+1)) ≤ some y := by
      rw [← hq, ← hy]
      exact b.property.monotoneOn hit.le ht
    have hPrev : a.val (i-1) = b.val (i-1) := hBefore _ (by omega)
    have hStepA := a.property.step (i-1) (by omega)
    have hStepB := b.property.step (i-1) (by omega)
    have hIdx : i-1+1 = i := by omega
    rw [hIdx, hPrev, hp] at hStepA
    rw [hIdx, hq] at hStepB
    rw [hp, hq] at hEarlier hNe
    rw [hq, hy]
    by_cases hFirst : i = 1
    · have hBot : b.val (i-1) = none := by simpa [hFirst, r, partitionBounds] using b.property.first
      rw [hBot] at hStepA hStepB
      have hpLen := cover_bottom_iff_length.mp hStepA
      have hqLen := cover_bottom_iff_length.mp hStepB
      have hKeyLt : key (some p) < key (some q) := by simpa [hFirst, AtomEarlier, AtomScore] using hEarlier
      have hLexLe := hReflect hKeyLt
      rw [partitionLabel_atom p hpLen, partitionLabel_atom q hqLen] at hLexLe
      have hLex := lt_of_le_of_ne hLexLe (fun h => hNe (congrArg some (atomLabel_injective hpLen hqLen h)))
      obtain ⟨p', z, hp'Len, hSwap, hp'z, hqz, hzy⟩ :=
        earlier_atom_common_cover hd hpLen hqLen hpy hqy hLex
      have hLabelLt : partitionLabel (some p') < partitionLabel (some q) := by
        rwa [partitionLabel_atom p' hp'Len, partitionLabel_atom q hqLen]
      have hSwapLt : AtomEarlier (· ⋖ ·) key bound b.val i (some p') (some q) := by
        simpa [hFirst, AtomEarlier, AtomScore] using hOrder hLabelLt
      refine ⟨some z, ⟨some p', ?_, ?_, ?_, hp'z⟩, hqz, hzy⟩
      · rw [hq]
        exact fun he => (Nat.lt_irrefl _) (he ▸ hOrder hLabelLt)
      · rw [hBot]
        exact cover_bottom_iff_length.mpr hp'Len
      · rwa [hq]
    · have hIdxEnd : i-1 ≤ r.height := by omega
      obtain ⟨p₀, hp₀⟩ := path_some b.property (i := i-1) (by omega) hIdxEnd
      rw [hp₀] at hStepA hStepB
      obtain ⟨z, hpz, hqz, hzy⟩ := upper_cover_of_two_merges hd hStepA hStepB
        (fun h => hNe (congrArg some h)) hpy hqy
      refine ⟨some z, ⟨some p, ?_, ?_, ?_, hpz⟩, hqz, hzy⟩
      · rwa [hq]
      · rwa [hp₀]
      · rwa [hq]
  have face_eq (s : Finset (SaganSundaram66Poset d (d*m+1))) :
      saganSundaram66Face s ↔ r.IsFace s := by
    simp only [saganSundaram66Face, RankedBounds.IsFace, proper_iff_rank hd]
    rfl
  have facet_eq (s : Finset (SaganSundaram66Poset d (d*m+1))) :
      saganSundaram66Facet s ↔ r.IsFacet s := by
    simp only [saganSundaram66Facet, RankedBounds.IsFacet, face_eq]
  simpa only [saganSundaram66Shellable, RankedBounds.Shellable, facet_eq] using hs

end SaganSundaram
