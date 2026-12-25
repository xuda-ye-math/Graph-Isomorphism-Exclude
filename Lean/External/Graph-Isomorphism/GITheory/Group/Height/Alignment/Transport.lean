module

public import GITheory.Group.Height.Alignment.Choose

@[expose] public section

/-!
# Invariance under transport of the row projections

Conjugation by a top lift permutes the rows and intertwines the
projections of the top kernel. If it also matches the original height
budgets, it transports the canonical cut, the selected classes, the
expanded kernel and the independent denominator.
-/

namespace GI.Height.Alignment.Links

open Function Subgroup

variable {K H I J : Type} [Group K] [Group H] {A : I → Type} {B : J → Type}
    [∀ i, Group (A i)] [∀ j, Group (B j)] (L : Links K A) (M : Links H B)

structure Transport where
  top : K ≃* H
  index : I ≃ J
  row : ∀ i, A i ≃* B (index i)
  intertwine : ∀ i x, M.row (index i) (top x) = row i (L.row i x)
  product : ∀ i, (L.W i).map (row i).toMonoidHom = M.W (index i)

variable {L M}

namespace Transport

variable (t : Transport L M) {i j : I}

theorem product_mem (i : I) (x : A i) :
    t.row i x ∈ M.W (t.index i) ↔ x ∈ L.W i := by
  rw [← t.product]
  exact mem_map_iff_mem (f := (t.row i).toMonoidHom) (t.row i).injective

theorem main_one (i : I) (x : A i) :
    mainMap (M.W (t.index i)) (t.row i x) = 1 ↔ mainMap (L.W i) x = 1 := by
  unfold mainMap
  rw [← MonoidHom.mem_ker,← MonoidHom.mem_ker,QuotientGroup.ker_mk',QuotientGroup.ker_mk',
    mem_centralizer_iff,mem_centralizer_iff]
  constructor
  · intro h y hy
    apply (t.row i).injective
    rw [map_mul,map_mul]
    exact h _ ((t.product_mem i y).mpr hy)
  intro h z hz
  obtain ⟨y,rfl⟩ := (t.row i).surjective z
  rw [← map_mul,← map_mul,h y ((t.product_mem i y).mp hz)]

theorem main_ker (i : I) (x : K) :
    t.top x ∈ (M.main (t.index i)).ker ↔ x ∈ (L.main i).ker := by
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,main,MonoidHom.comp_apply,t.intertwine,t.main_one]
  rfl

theorem remainder_ker (i : I) (x : K) :
    t.top x ∈ (M.remainder (t.index i)).ker ↔ x ∈ (L.remainder i).ker := by
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,M.remainder_iff,L.remainder_iff,
    t.intertwine,t.product_mem]

theorem main_le (j i : I) :
    (M.main (t.index j)).ker ≤ (M.main (t.index i)).ker ↔ (L.main j).ker ≤ (L.main i).ker := by
  constructor
  · exact fun h x hx => (t.main_ker i x).mp (h ((t.main_ker j x).mpr hx))
  intro h y hy
  obtain ⟨x,rfl⟩ := t.top.surjective y
  exact (t.main_ker i x).mpr (h ((t.main_ker j x).mp hy))

theorem linked (i j : I) :
    (M.main (t.index i)).ker = (M.main (t.index j)).ker ↔ (L.main i).ker = (L.main j).ker := by
  rw [le_antisymm_iff,le_antisymm_iff,t.main_le,t.main_le]

theorem remainder_le (j i : I) :
    (M.remainder (t.index j)).ker ≤ (M.main (t.index i)).ker ↔
      (L.remainder j).ker ≤ (L.main i).ker := by
  constructor
  · exact fun h x hx => (t.main_ker i x).mp (h ((t.remainder_ker j x).mpr hx))
  intro h y hy
  obtain ⟨x,rfl⟩ := t.top.surjective y
  exact (t.main_ker i x).mpr (h ((t.remainder_ker j x).mp hy))

theorem selected (i : I) : M.Selected (t.index i) ↔ L.Selected i := by
  unfold Selected
  rw [ t.index.surjective.forall, t.index.surjective.forall (p := fun k =>
    (M.main k).ker ≤ (M.main (t.index i)).ker → (M.main k).ker = (M.main (t.index i)).ker)]
  simp only [t.remainder_le,t.main_le,t.linked]

theorem value (i : I) (x : K) (v : A i) :
    M.main (t.index i) (t.top x) = mainMap (M.W (t.index i)) (t.row i v) ↔
      L.main i x = mainMap (L.W i) v := by
  rw [main,main,MonoidHom.comp_apply,MonoidHom.comp_apply,t.intertwine,
    ← mul_inv_eq_one,← map_inv,← map_mul,← map_inv,← map_mul,t.main_one,map_mul,map_inv,
    mul_inv_eq_one]

variable {v : ∀ i, A i} {w : ∀ j, B j} (hw : ∀ i, w (t.index i) = t.row i (v i))

include hw

theorem expanded : w ∈ M.expanded ↔ v ∈ L.expanded := by
  constructor
  · intro h i hi j he
    obtain ⟨y,h₁,h₂⟩ := h _ ((t.selected i).mpr hi) _ ((t.linked i j).mpr he)
    obtain ⟨x,rfl⟩ := t.top.surjective y
    rw [hw,t.value] at h₁ h₂
    exact ⟨x,h₁,h₂⟩
  intro h a ha b he
  obtain ⟨i,rfl⟩ := t.index.surjective a
  obtain ⟨j,rfl⟩ := t.index.surjective b
  obtain ⟨x,h₁,h₂⟩ := h i ((t.selected i).mp ha) j ((t.linked i j).mp he)
  refine ⟨t.top x,?_,?_⟩
  · rw [hw,t.value]
    exact h₁
  rw [hw,t.value]
  exact h₂

theorem denominator : w ∈ M.denominator ↔ v ∈ L.denominator := by
  constructor
  · intro h
    constructor
    · intro i
      exact (t.product_mem i _).mp ((hw i) ▸ h.1 (t.index i))
    intro i hi
    apply (t.row i).injective
    rw [← hw,map_one]
    exact h.2 _ (mt (t.selected i).mp hi)
  intro h
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := t.index.surjective j
    rw [hw,t.product_mem]
    exact h.1 i
  intro j hj
  obtain ⟨i,rfl⟩ := t.index.surjective j
  rw [hw,h.2 i (mt (t.selected i).mpr hj),map_one]

end Transport

variable [∀ i, Finite (A i)] [∀ j, Finite (B j)]
    (f : ∀ i, K →* A i) (hf : ∀ i, Surjective (f i))
    (g : ∀ i, H →* B i) (hg : ∀ i, Surjective (g i)) {Φ : ℝ}
    {j : I → ℕ} {k : J → ℕ}
    (h : ∀ i, Available (A i) (j i) Φ) (h' : ∀ i, Available (B i) (k i) Φ)

noncomputable def chooseTransport (a : K ≃* H) (σ : I ≃ J) (r : ∀ i, A i ≃* B (σ i))
    (ha : ∀ i x, g (σ i) (a x) = r i (f i x)) (hj : ∀ i, j i = k (σ i)) :
    Transport (choose f hf h) (choose g hg h') where
  top := a
  index := σ
  row := r
  intertwine := ha
  product i := by rw [choose_W,choose_W,hj,cut_congr]

end GI.Height.Alignment.Links
