module

public import GITheory.Vector.Affine.Principal.FieldAction

@[expose] public section

/-!
# The algebra attached to an active normal layer

Adjoin the whole original commutant, even when the subgroup by itself
generates a smaller algebra. The center then contains the commutant and
is normalized by the original action.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

def layerAlgebra (U : Subgroup G) :=
  Algebra.adjoin F (((ρ.intertwiners ⊤) : Set (End F V)) ∪
    Set.range fun u : U => ρ.act u.val)

theorem layer_contains (U : Subgroup G) : ρ.intertwiners ⊤ ≤ ρ.layerAlgebra U :=
  fun _ h => Algebra.subset_adjoin (Or.inl h)

theorem layer_mem {U : Subgroup G} {u : G} (hu : u ∈ U) : ρ.act u ∈ ρ.layerAlgebra U :=
  Algebra.subset_adjoin (Or.inr ⟨⟨u,hu⟩,rfl⟩)

theorem layer_le {U W : Subgroup G} (h : U ≤ W) : ρ.layerAlgebra U ≤ ρ.layerAlgebra W := by
  apply Algebra.adjoin_le
  rintro T (ht | ⟨u,rfl⟩)
  · exact ρ.layer_contains _ ht
  · exact ρ.layer_mem (h u.property)

theorem layer_normal (U : Subgroup G) [U.Normal] : ρ.Normalizes (ρ.layerAlgebra U) := by
  apply ρ.normalizes_adjoin
  rintro g T (ht | ⟨u,rfl⟩)
  · rw [(ρ.intertwiners_iff _ _).mp ht g (Subgroup.mem_top _)]
    exact Or.inl ht
  · rw [ρ.onEnd_act]
    exact Or.inr ⟨⟨_,Subgroup.Normal.conj_mem' inferInstance _ u.property g⟩,rfl⟩

def layerCenter (U : Subgroup G) :=
  ρ.layerAlgebra U ⊓ Subalgebra.centralizer F (ρ.layerAlgebra U : Set (End F V))

theorem layer_center_iff (U : Subgroup G) (T : End F V) :
    T ∈ ρ.layerCenter U ↔ T ∈ ρ.layerAlgebra U ∧
      ∀ W ∈ ρ.layerAlgebra U, W*T = T*W := by
  exact and_congr_right (fun _ => Subalgebra.mem_centralizer_iff _)

instance layer_commutative (U : Subgroup G) : IsMulCommutative (ρ.layerCenter U) := by
  apply isMulCommutative_iff.mpr
  intro x y
  exact Subtype.ext (((ρ.layer_center_iff _ _).mp y.property).2 x.val x.property.1)

theorem layer_center_normal (U : Subgroup G) [U.Normal] : ρ.Normalizes (ρ.layerCenter U) := by
  intro g T ht
  obtain ⟨hm,hc⟩ := (ρ.layer_center_iff _ _).mp ht
  refine (ρ.layer_center_iff _ _).mpr ⟨ρ.layer_normal U g T hm,?_⟩
  intro W hw
  have he := congrArg (ρ.onEnd.act g) (hc _ (ρ.layer_normal U g⁻¹ W hw))
  have hmul (a b : End F V) : ρ.onEnd.act g (a*b) = ρ.onEnd.act g a * ρ.onEnd.act g b :=
    map_mul (LinearEquiv.conjAlgEquiv F (ρ.equiv g)) a b
  rwa [hmul,hmul,show ρ.onEnd.act g (ρ.onEnd.act g⁻¹ W) = W from
    ρ.onEnd.vectors.inv_act _ _] at he

theorem layer_center_contains (U : Subgroup G) (he : IsField (ρ.intertwiners ⊤)) :
    ρ.intertwiners ⊤ ≤ ρ.layerCenter U := by
  intro T ht
  refine (ρ.layer_center_iff _ _).mpr ⟨ρ.layer_contains U ht,?_⟩
  have hle : ρ.layerAlgebra U ≤ Subalgebra.centralizer F {T} := by
    apply Algebra.adjoin_le
    intro W hw
    apply (Subalgebra.mem_centralizer_iff _).mpr
    intro Z hz
    rw [Set.mem_singleton_iff.mp hz]
    rcases hw with hw | ⟨u,rfl⟩
    · exact congrArg Subtype.val (he.mul_comm (⟨T,ht⟩ : ρ.intertwiners ⊤) ⟨W,hw⟩)
    · exact ((ρ.intertwines_iff _ _).mp ht u.val (Subgroup.mem_top _)).symm
  exact fun W hw => ((Subalgebra.mem_centralizer_iff _).mp (hle hw) T rfl).symm

end GI.FiniteAlgebra.LinearRight
