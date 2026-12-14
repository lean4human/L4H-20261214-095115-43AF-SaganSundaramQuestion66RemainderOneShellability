import SaganShellability.RankedChains
import SaganShellability.SingletonPartitions

namespace SaganSundaram

def properCuts {d n : ℕ} (p : Partition d n) : Finset (Finset (Fin n)) :=
  (Finset.Ioo 0 p.val.length).image (saganSundaram66Prefix p.val)

theorem refines_iff_properCuts_subset {d n : ℕ} {p q : Partition d n} :
    saganSundaram66Refines (some p) (some q) ↔ properCuts q ⊆ properCuts p := by
  unfold properCuts
  constructor
  · intro h cut hCut
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hCut
    obtain ⟨hiPos, hiEnd⟩ := Finset.mem_Ioo.mp hi
    obtain ⟨j, hj, hjEnd, hEq⟩ := h i hiPos hiEnd
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hj, hjEnd⟩, hEq⟩
  · intro h i hi hiEnd
    have hIn : saganSundaram66Prefix q.val i ∈
        (Finset.Ioo 0 q.val.length).image (saganSundaram66Prefix q.val) :=
      Finset.mem_image.mpr ⟨i, Finset.mem_Ioo.mpr ⟨hi, hiEnd⟩, rfl⟩
    obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp (h hIn)
    exact ⟨j, (Finset.mem_Ioo.mp hj).1, (Finset.mem_Ioo.mp hj).2, hEq⟩

instance (d n : ℕ) : Finite (Partition d n) :=
  Finite.of_injective (properCuts (d := d) (n := n)) (fun p q h =>
    Option.some.inj ((partitionOrder d n).le_antisymm _ _
      (refines_iff_properCuts_subset.mpr h.ge) (refines_iff_properCuts_subset.mpr h.le)))

def partitionRank (d n : ℕ) : SaganSundaram66Poset d n → ℕ
  | none => 0
  | some p => (n - p.val.length) / d + 1

theorem partitionRank_strict {d n : ℕ} (hd : 0 < d) : StrictMono (partitionRank d n) := by
  intro p q hpq
  cases p with
  | none =>
    cases q with
    | none => exact hpq.false.elim
    | some q => exact Nat.succ_pos _
  | some p =>
    cases q with
    | none => exact (show False from hpq.le).elim
    | some q =>
      have hLen := less_length_of_refinement hpq
      have hGap := length_drop_ge hpq
      have hP := length_le_labels p
      have hQ := length_le_labels q
      have hDelta : n - p.val.length + d ≤ n - q.val.length := by omega
      have hDiv := Nat.div_le_div_right (a := n - p.val.length + d) (b := n - q.val.length) (c := d) hDelta
      change (n - p.val.length) / d + 1 < (n - q.val.length) / d + 1
      rw [Nat.add_div_of_dvd_left (dvd_refl d), Nat.div_self hd] at hDiv
      omega

theorem partitionRank_cover {d n : ℕ} (hd : 0 < d) {p q : SaganSundaram66Poset d n}
    (h : p ⋖ q) : partitionRank d n q = partitionRank d n p + 1 := by
  cases p with
  | none =>
    cases q with
    | none => exact h.lt.false.elim
    | some q => simp [partitionRank, cover_bottom_iff_length.mp h]
  | some p =>
    cases q with
    | none => exact (show False from h.le).elim
    | some q =>
      have hLen := cover_drop hd h
      have hp := length_le_labels p
      have hEq : n - q.val.length = n - p.val.length + d := by omega
      simp [partitionRank, hEq, Nat.add_div_of_dvd_left (dvd_refl d), Nat.div_self hd]

def partitionBounds (d m : ℕ) (hd : 0 < d) : RankedBounds (SaganSundaram66Poset d (d * m + 1)) where
  bottom := none
  top := some (oneBlock (Nat.succ_pos _) (Nat.modulus_mul_add_modEq_iff.mpr Nat.ModEq.rfl))
  bottom_le _ := trivial
  le_top _ := all_refine_oneBlock _ _ _
  rank := partitionRank d (d * m + 1)
  rank_bottom := rfl
  strict := partitionRank_strict hd
  cover_rank := partitionRank_cover hd

theorem proper_iff_rank {d m : ℕ} (hd : 0 < d) (p : SaganSundaram66Poset d (d*m+1)) :
    saganSundaram66Proper p ↔ 0 < (partitionBounds d m hd).rank p ∧
      (partitionBounds d m hd).rank p < (partitionBounds d m hd).height := by
  let bounds := partitionBounds d m hd
  cases p with
  | none => simp [saganSundaram66Proper, partitionBounds, partitionRank]
  | some p =>
    have hPos : 0 < bounds.rank (some p) := Nat.succ_pos _
    rw [show (partitionBounds d m hd).rank (some p) = bounds.rank (some p) from rfl, and_iff_right hPos]
    change 1 < p.val.length ↔ bounds.rank (some p) < bounds.rank bounds.top
    have hLe := bounds.le_top (some p)
    constructor
    · intro hLen
      apply bounds.strict (lt_of_le_of_ne hLe ?_)
      intro eq
      have hEq : p = oneBlock _ _ := Option.some.inj eq
      rw [hEq] at hLen
      exact (lt_irrefl 1) hLen
    · intro h
      by_contra! hLen
      have hEq : p.val.length = 1 := Nat.le_antisymm hLen (length_pos p (Nat.succ_pos _))
      have hpEq : p = oneBlock _ _ := eq_of_refines_of_length hLe hEq
      exact (lt_irrefl _) (congrArg (fun q => bounds.rank (some q)) hpEq ▸ h)

end SaganSundaram
