import SaganShellability.RankedChains

namespace SaganSundaram

variable {α : Type*} [PartialOrder α] [DecidableEq α] (r : RankedBounds α)

def RankedBounds.IsFace (s : Finset α) : Prop :=
  (∀ x ∈ s, 0 < r.rank x ∧ r.rank x < r.height) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x

def RankedBounds.IsFacet (s : Finset α) : Prop :=
  r.IsFace s ∧ ∀ t : Finset α, r.IsFace t → s ⊆ t → t ⊆ s

def RankedBounds.interior (f : ℕ → α) : Finset α := (Finset.Ioo 0 r.height).image f

theorem RankedBounds.mem_interior {f : ℕ → α} {x : α} :
    x ∈ r.interior f ↔ ∃ k, 0 < k ∧ k < r.height ∧ f k = x := by
  simp [RankedBounds.interior, and_assoc]

theorem RankedBounds.Path.node_of_mem {r : RankedBounds α} {f : ℕ → α} (hf : r.Path f)
    {x : α} (hx : x ∈ r.interior f) : 0 < r.rank x ∧ r.rank x < r.height ∧ f (r.rank x) = x := by
  obtain ⟨k, hp, he, rfl⟩ := r.mem_interior.mp hx
  rw [hf.rank_eq he.le]
  exact ⟨hp, he, rfl⟩

theorem RankedBounds.Path.interior_face {r : RankedBounds α} {f : ℕ → α} (hf : r.Path f) :
    r.IsFace (r.interior f) := by
  refine ⟨fun x hx => ⟨(hf.node_of_mem hx).1, (hf.node_of_mem hx).2.1⟩, ?_⟩
  intro x hx y hy
  obtain ⟨i, _, hi, rfl⟩ := r.mem_interior.mp hx
  obtain ⟨j, _, hj, rfl⟩ := r.mem_interior.mp hy
  rcases Nat.le_total i j with h | h
  · exact Or.inl (hf.monotoneOn h hj.le)
  · exact Or.inr (hf.monotoneOn h hi.le)

theorem RankedBounds.Path.interior_facet {r : RankedBounds α} {f : ℕ → α} (hf : r.Path f) :
    r.IsFacet (r.interior f) := by
  refine ⟨hf.interior_face, ?_⟩
  intro s hs hSub x hx
  obtain ⟨hPos, hEnd⟩ := hs.1 x hx
  have hOwn : f (r.rank x) ∈ r.interior f := r.mem_interior.mpr ⟨r.rank x, hPos, hEnd, rfl⟩
  have hEq := hf.rank_eq hEnd.le
  have hComp := hs.2 x hx (f (r.rank x)) (hSub hOwn)
  have he : f (r.rank x) = x := by
    apply r.eq_of_le_of_rank_eq ?_ hEq
    exact r.le_of_comparable_rank hComp.symm hEq.le
  rwa [he] at hOwn

theorem RankedBounds.Path.ext_nodes {r : RankedBounds α} {f g : ℕ → α} (hf : r.Path f) (hg : r.Path g)
    (h : r.interior f = r.interior g) : f = g := by
  funext i
  by_cases hPos : 0 < i
  · by_cases hEnd : i < r.height
    · have hIn : f i ∈ r.interior g := h ▸ r.mem_interior.mpr ⟨i, hPos, hEnd, rfl⟩
      have hEq := (hg.node_of_mem hIn).2.2
      rwa [hf.rank_eq hEnd.le, eq_comm] at hEq
    · exact (hf.last i (by omega)).trans (hg.last i (by omega)).symm
  · have hi : i = 0 := by omega
    simpa [hi] using hf.first.trans hg.first.symm

omit [DecidableEq α] in
theorem RankedBounds.max_chain_has_rank [Finite α] {s : Set α} (hs : IsMaxChain (· ≤ ·) s) :
    ∀ i ≤ r.height, ∃ x ∈ s, r.rank x = i := by
  classical
  have hBottom : r.bottom ∈ s :=
    (hs.2 (hs.1.insert fun x _ _ => Or.inl (r.bottom_le x)) (Set.subset_insert _ _)).symm ▸ Set.mem_insert _ _
  have hTop : r.top ∈ s :=
    (hs.2 (hs.1.insert fun x _ _ => Or.inr (r.le_top x)) (Set.subset_insert _ _)).symm ▸ Set.mem_insert _ _
  intro i hi
  induction i with
  | zero => exact ⟨r.bottom, hBottom, r.rank_bottom⟩
  | succ i ih =>
    obtain ⟨x, hx, hRank⟩ := ih (by omega)
    have hex : ∃ k, i < k ∧ ∃ y ∈ s, r.rank y = k := ⟨r.height, hi, r.top, hTop, rfl⟩
    let k := Nat.find hex
    obtain ⟨hk, y, hy, hYRank⟩ : i < k ∧ ∃ y ∈ s, r.rank y = k := Nat.find_spec hex
    have xyComp := hs.1.total hx hy
    have hxy : x < y := by
      apply lt_of_le_of_ne (r.le_of_comparable_rank xyComp (by omega))
      intro eq
      rw [eq] at hRank
      omega
    obtain ⟨z, hz, hzy⟩ := exists_covBy_le_of_lt hxy
    have hzRank : r.rank z = i + 1 := (r.cover_rank hz).trans (by rw [hRank])
    have hInsert : IsChain (· ≤ ·) (insert z s) := by
      apply hs.1.insert
      intro a ha _
      by_cases hARank : r.rank a ≤ i
      · exact Or.inr ((r.le_of_comparable_rank (hs.1.total ha hx) (by omega)).trans hz.le)
      · have hkLe : k ≤ r.rank a := Nat.find_min' hex ⟨by omega, a, ha, rfl⟩
        exact Or.inl (hzy.trans (r.le_of_comparable_rank (hs.1.total hy ha) (by omega)))
    exact ⟨z, (hs.2 hInsert (Set.subset_insert _ _)).symm ▸ Set.mem_insert _ _, hzRank⟩

theorem RankedBounds.facet_eq_interior [Finite α] {s : Finset α} (hs : r.IsFacet s) :
    ∃ f, r.Path f ∧ r.interior f = s := by
  classical
  have hChain : IsChain (· ≤ ·) (s : Set α) := fun _ hx _ hy _ => hs.1.2 _ hx _ hy
  obtain ⟨M, hM, hSub⟩ := hChain.exists_maxChain
  have existsRank (k : ℕ) (hk : k ≤ r.height) := r.max_chain_has_rank hM k hk
  let f k := if hk : k ≤ r.height then Classical.choose (existsRank k hk) else r.top
  have hf {k : ℕ} (hk : k ≤ r.height) : f k ∈ M ∧ r.rank (f k) = k := by
    simpa only [f, dite_eq_left hk] using Classical.choose_spec (existsRank k hk)
  have hPath : r.Path f := by
    refine ⟨?_, ?_, ?_⟩
    · exact (r.eq_of_le_of_rank_eq (r.bottom_le _) (r.rank_bottom.trans (hf (Nat.zero_le _)).2.symm)).symm
    · intro k hk
      by_cases he : k = r.height
      · subst k
        exact r.eq_of_le_of_rank_eq (r.le_top _) (hf le_rfl).2
      · exact dite_eq_right (by omega)
    · intro k hk
      have hNow := hf hk.le
      have hNext : f (k + 1) ∈ M ∧ r.rank (f (k + 1)) = k + 1 := hf (Nat.succ_le_of_lt hk)
      have hLess : f k < f (k + 1) := by
        apply lt_of_le_of_ne (r.le_of_comparable_rank (hM.1.total hNow.1 hNext.1) (by omega))
        intro eq
        rw [eq] at hNow
        omega
      refine ⟨hLess, ?_⟩
      intro x hx hy
      have h1 := r.strict hx
      have h2 := r.strict hy
      omega
  have hIncl : s ⊆ r.interior f := by
    intro x hx
    obtain ⟨hp, he⟩ := hs.1.1 x hx
    have hOwn := hf he.le
    refine r.mem_interior.mpr ⟨r.rank x, hp, he, ?_⟩
    have hComp := hM.1.total hOwn.1 (hSub hx)
    exact r.eq_of_le_of_rank_eq (r.le_of_comparable_rank hComp hOwn.2.le) hOwn.2
  exact ⟨f, hPath, Finset.Subset.antisymm (hs.2 _ hPath.interior_face hIncl) hIncl⟩

end SaganSundaram
