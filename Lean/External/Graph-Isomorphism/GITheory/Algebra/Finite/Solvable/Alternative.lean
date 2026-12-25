module

public import GITheory.Algebra.Finite.Solvable.Blocks
public import GITheory.Algebra.Finite.Scalar.Algebra

@[expose] public section

/-!
# Structural branching alternatives for solvable linear actions

For a simple module, a small-index subgroup has commuting action or
preserves a spanning family of smaller subspaces. The latter index is
paid for by the ratio of the ambient dimension to the size of a piece.
All indices refer to the original acting group, including any kernel.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module GI.Linear Solvable
open scoped GI.Linear

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

def left : G →* (V ≃ₗ[F] V) where
  toFun g := {
    toLinearMap := ρ.act g⁻¹
    invFun := ρ.act g
    left_inv := fun v => ρ.vectors.inv_act v g
    right_inv := fun v => ρ.vectors.act_inv v g }
  map_one' := LinearEquiv.ext fun v => by
    change ρ.act (1 : G)⁻¹ v = v
    rw [inv_one,ρ.act_one]
  map_mul' g h := LinearEquiv.ext fun v => by
    change ρ.act (g*h)⁻¹ v = ρ.act g⁻¹ (ρ.act h⁻¹ v)
    rw [mul_inv_rev,ρ.act_mul]

theorem left_apply (g : G) (v : V) : ρ.left g v = ρ.act g⁻¹ v := rfl

theorem left_simple [Nontrivial V] (h : ρ.Simple) : Irreducible ρ.left.range.subtype := by
  apply Irreducible.range
  refine ⟨inferInstance,fun U hu => h U ?_⟩
  intro g
  rintro _ ⟨v,hv,rfl⟩
  simpa only [ρ.left_apply,inv_inv] using hu g⁻¹ v hv

def Commuting (L : Subgroup G) : Prop :=
  ∀ g ∈ L, ∀ h ∈ L, Commute (ρ.act g) (ρ.act h)

def Pieces (L : Subgroup G) (m : ℕ) (W : Fin m → Submodule F V) : Prop :=
  (⨆ i, W i) = ⊤ ∧
  (∀ i, m * finrank F (W i) ≤ finrank F V) ∧
    ∀ i, ∀ g ∈ L, (W i).map (ρ.act g) ≤ W i

theorem pull_commuting (A : Subgroup ρ.left.range) [IsMulCommutative A] :
    ρ.Commuting (A.comap ρ.left.rangeRestrict) := by
  intro g hg h hh
  have he : ρ.left.rangeRestrict g⁻¹ * ρ.left.rangeRestrict h⁻¹ =
      ρ.left.rangeRestrict h⁻¹ * ρ.left.rangeRestrict g⁻¹ :=
    setLike_mul_comm (show ρ.left.rangeRestrict g⁻¹ ∈ A from
      (A.comap ρ.left.rangeRestrict).inv_mem hg)
      (show ρ.left.rangeRestrict h⁻¹ ∈ A from (A.comap ρ.left.rangeRestrict).inv_mem hh)
  have he' : ρ.act g⁻¹⁻¹ * ρ.act h⁻¹⁻¹ = ρ.act h⁻¹⁻¹ * ρ.act g⁻¹⁻¹ :=
    congrArg (fun z : ρ.left.range => z.val.toLinearMap) he
  rwa [inv_inv,inv_inv] at he'

variable [Finite V] [Group.IsSolvable G]

theorem imprimitive_split [Nontrivial V] (h : ρ.Simple) {t : ℕ} (ht : 2 ≤ t)
    (B : GI.Linear.Blocks ρ.left.range t) :
    ∃ (m : ℕ) (L : Subgroup G) (W : Fin m → Submodule F V),
      2 ≤ m ∧ L.index ≤ m^14 ∧ ρ.Pieces L m W := by
  let π := RightAction.ofPerm (B.perm.comp ρ.left.rangeRestrict)
  have hi := ρ.left_simple h
  have hπ : π.Transitive := by
    intro i j
    obtain ⟨g,hg⟩ := B.transitive hi i j
    obtain ⟨g,rfl⟩ := ρ.left.rangeRestrict_surjective g
    refine ⟨g⁻¹,?_⟩
    rw [show π = _ from rfl,RightAction.ofPerm_act,map_inv,inv_inv]
    exact hg
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
  obtain ⟨r,hr⟩ := π.exists_maximalPartition
  let τ := π.onBlocks r hr.invariant
  let e := (Finite.equivFin (Quotient r)).symm
  refine ⟨_,τ.toPerm.ker,fun i => blockSpace B.space (e i),hr.card.1,
    primitive_kernel (hr.primitive hπ),?_,?_,?_⟩
  · rw [Equiv.iSup_comp]
    apply blockSpace_spans
    apply top_unique
    intro v _
    obtain ⟨z,rfl⟩ := B.sum.2 v
    exact Submodule.sum_mem _ fun i _ => (le_iSup B.space i) (z i).property
  · intro i
    apply blockSpace_rank B.space hπ hr.invariant
    · intro i j
      obtain ⟨g,hg⟩ := B.transitive hi i j
      exact (B.transport g hg).finrank_eq
    rw [← Module.finrank_pi_fintype]
    exact B.coordinates.finrank_eq.symm.le
  · intro i g hg
    apply blockSpace_preserve B.space hr.invariant (e i) hg
    intro j
    rintro _ ⟨v,hv,rfl⟩
    have he := B.move (ρ.left.rangeRestrict g⁻¹) j ⟨v,hv⟩
    change ρ.act g⁻¹⁻¹ v ∈ B.space (B.perm (ρ.left.rangeRestrict g⁻¹) j) at he
    rw [inv_inv,map_inv,map_inv] at he
    exact he

theorem simple_alternative [Nontrivial V] (h : ρ.Simple) :
    (∃ L : Subgroup G, L.index ≤ (finrank F V)^29 ∧ ρ.Commuting L) ∨
    ∃ (m : ℕ) (L : Subgroup G) (W : Fin m → Submodule F V),
      2 ≤ m ∧ L.index ≤ m^14 ∧ ρ.Pieces L m W := by
  by_cases hp : ∀ t, 2 ≤ t → IsEmpty (GI.Linear.Blocks ρ.left.range t)
  · have : Group.IsSolvable ρ.left.range :=
      Group.isSolvable_of_surjective ρ.left.rangeRestrict_surjective
    obtain ⟨A,_,_,ha⟩ := primitive_index (H := ρ.left.range) ⟨ρ.left_simple h,hp⟩
    exact Or.inl ⟨A.comap ρ.left.rangeRestrict,
      (A.index_comap_of_surjective ρ.left.rangeRestrict_surjective).le.trans ha,
      ρ.pull_commuting A⟩
  push Not at hp
  obtain ⟨t,ht,⟨B⟩⟩ := hp
  exact Or.inr (ρ.imprimitive_split h ht B)

end GI.FiniteAlgebra.LinearRight
