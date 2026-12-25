module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.FieldStab

@[expose] public section

/-!
# Blocks of children under one factor

Inside a normal factor take the elements fixing a center and its center
field. Together with the stabilizer of a child they generate a subgroup
whose orbit of the child is the orbit under the factor part alone. Its
cosets index a transitive system of blocks of children.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components
open GI.FiniteAlgebra Module Equiv

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (M : Motion F ρ C) (B : Subgroup G)

/-- The part of a factor fixing a center and its center field. -/
def side (i : I) : Subgroup G := B ⊓ fieldStab M i

theorem side_le (i : I) : side M B i ≤ B := inf_le_left

theorem side_le_stabilizer (i : I) : side M B i ≤ ρ.stabilizer i :=
  inf_le_right.trans (fieldStab_le M i)

/-- The two sides of commuting factors commute. -/
theorem side_commute {B' : Subgroup G} (h : ∀ a ∈ B, ∀ b ∈ B', a * b = b * a) (i j : I)
    {a b : G} (ha : a ∈ side M B i) (hb : b ∈ side M B' j) : a * b = b * a :=
  h a ha.1 b hb.1

variable [B.Normal]

/-- Conjugation carries a side to its counterpart at the moved center. -/
theorem side_conj (i : I) (g : G) {h : G} (hh : h ∈ side M B i) :
    g⁻¹ * h * g ∈ side M B (ρ.act i g) := by
  refine ⟨?_, fieldStab_conj M i g hh.2⟩
  have e := ‹B.Normal›.conj_mem h hh.1 g⁻¹
  rwa [inv_inv] at e

theorem stabilizer_le_normalizer (i : I) : ρ.stabilizer i ≤ Subgroup.normalizer (side M B i : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have hg' : g⁻¹ ∈ ρ.stabilizer i := (ρ.stabilizer i).inv_mem hg
    have e := side_conj M B i g⁻¹ hh
    rwa [inv_inv, (ρ.mem_stabilizer i g⁻¹).mp hg'] at e
  · intro hh
    have e := side_conj M B i g hh
    rw [(ρ.mem_stabilizer i g).mp hg] at e
    have e' : g⁻¹ * (g * h * g⁻¹) * g = h := by group
    rwa [e'] at e

variable (σ : RightAction G Z) (c : Z → I) (hc : ∀ z g, c (σ.act z g) = ρ.act (c z) g)

/-- The subgroup whose cosets index the blocks of children of one factor. -/
def blockGroup (z : Z) : Subgroup G := σ.stabilizer z ⊔ side M B (c z)

include hc

omit [B.Normal] in
theorem child_stabilizer_le (z : Z) : σ.stabilizer z ≤ ρ.stabilizer (c z) := by
  intro g hg
  rw [RightAction.mem_stabilizer, ← hc, (σ.mem_stabilizer z g).mp hg]

omit [B.Normal] in
/-- The block subgroup fixes the center of its child. -/
theorem blockGroup_le (z : Z) : blockGroup M B σ c z ≤ ρ.stabilizer (c z) :=
  sup_le (child_stabilizer_le σ c hc z) (side_le_stabilizer M B (c z))

/-- Every element of the block subgroup is a stabilizer element times a side element. -/
theorem mem_blockGroup (z : Z) {g : G} (hg : g ∈ blockGroup M B σ c z) :
    ∃ s ∈ σ.stabilizer z, ∃ x ∈ side M B (c z), g = s * x := by
  have e := Subgroup.coe_mul_of_left_le_normalizer_right (σ.stabilizer z) (side M B (c z))
    ((child_stabilizer_le σ c hc z).trans (stabilizer_le_normalizer M B (c z)))
  have hg' : g ∈ ((σ.stabilizer z ⊔ side M B (c z) : Subgroup G) : Set G) := hg
  rw [e] at hg'
  obtain ⟨s, hs, x, hx, rfl⟩ := Set.mem_mul.mp hg'
  exact ⟨s, hs, x, hx, rfl⟩

/-- The orbit of a child under its block subgroup is its orbit under the side. -/
theorem blockGroup_orbit (z : Z) (w : Z) :
    (∃ g ∈ blockGroup M B σ c z, σ.act z g = w) ↔ ∃ x ∈ side M B (c z), σ.act z x = w := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_blockGroup M B σ c hc z hg
    refine ⟨x, hx, ?_⟩
    rw [σ.act_mul, (σ.mem_stabilizer z s).mp hs]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, Subgroup.mem_sup_right hx, rfl⟩

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
