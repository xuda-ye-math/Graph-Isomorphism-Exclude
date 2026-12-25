module

public import GITheory.Vector.Affine.Principal.LayerSimple
public import GITheory.Vector.Affine.Principal.Product

@[expose] public section

/-!
# Dimensions over the full commutant

The degree of an active algebra is its dimension over E, and is
computed as a quotient of prime-field ranks. The scalar tower and
centrality facts are only needed for the dimension certificates.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

variable (he : IsField (ρ.intertwiners ⊤)) (J : Subgroup G)

noncomputable def slotDegree := finrank F (ρ.layerAlgebra J) / finrank F (ρ.intertwiners ⊤)

@[instance_reducible] noncomputable def overField (he : IsField (ρ.intertwiners ⊤)) :
    let _ := he.toField
    Algebra (ρ.intertwiners ⊤) (ρ.layerAlgebra J) := by
  let _ := he.toField
  let f := (Subalgebra.inclusion (ρ.layer_contains J)).toRingHom
  exact f.toAlgebra' (fun x y => Subtype.ext
    (((ρ.layer_center_iff _ _).mp (ρ.layer_center_contains J he x.property)).2
      y.val y.property).symm)

theorem overField_central (he : IsField (ρ.intertwiners ⊤))
    (hc : ρ.layerCenter J = ρ.intertwiners ⊤) :
    let _ := he.toField
    let _ := ρ.overField J he
    Algebra.IsCentral (ρ.intertwiners ⊤) (ρ.layerAlgebra J) := by
  let _ := he.toField
  let _ := ρ.overField J he
  constructor
  intro x hx
  have hm : x.val ∈ ρ.intertwiners ⊤ := by
    rw [← hc]
    exact (ρ.layer_center_iff _ _).mpr ⟨x.property,fun y hy =>
      congrArg Subtype.val (Subalgebra.mem_center_iff.mp hx ⟨y,hy⟩)⟩
  exact Algebra.mem_bot.mpr ⟨⟨x.val,hm⟩,rfl⟩

variable [Finite V]

theorem slotDegree_eq (he : IsField (ρ.intertwiners ⊤)) :
    let _ := he.toField
    let _ := ρ.overField J he
    ρ.slotDegree J = finrank (ρ.intertwiners ⊤) (ρ.layerAlgebra J) := by
  let _ := he.toField
  let _ := ρ.overField J he
  have : IsScalarTower F (ρ.intertwiners ⊤) (ρ.layerAlgebra J) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [slotDegree,← finrank_mul_finrank F (ρ.intertwiners ⊤) (ρ.layerAlgebra J)]
  exact Nat.mul_div_cancel_left _ finrank_pos

include he in
theorem slotDegree_mul :
    finrank F (ρ.intertwiners ⊤) * ρ.slotDegree J = finrank F (ρ.layerAlgebra J) := by
  let _ := he.toField
  let _ := ρ.overField J he
  have : IsScalarTower F (ρ.intertwiners ⊤) (ρ.layerAlgebra J) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [ρ.slotDegree_eq J he]
  exact finrank_mul_finrank _ _ _

include he in
theorem slotDegree_two (ha : ∃ g ∈ J, ρ.act g ∉ ρ.intertwiners ⊤) : 2 ≤ ρ.slotDegree J := by
  obtain ⟨g,hg,hne⟩ := ha
  have hlt : (ρ.intertwiners ⊤).toSubmodule < (ρ.layerAlgebra J).toSubmodule :=
    lt_of_le_not_ge (ρ.layer_contains J) (fun h => hne (h (ρ.layer_mem hg)))
  have h : finrank F (ρ.intertwiners ⊤) < finrank F (ρ.layerAlgebra J) :=
    by simpa only [Subalgebra.finrank_toSubmodule] using Submodule.finrank_lt_finrank_of_lt hlt
  rw [← ρ.slotDegree_mul he J] at h
  by_contra! hn
  exact h.not_ge ((Nat.mul_le_mul_left _ (show ρ.slotDegree J ≤ 1 from by omega)).trans
    (Nat.mul_one _).le)

theorem slotDegree_le : ρ.slotDegree J ≤ finrank F V ^ 2 := by
  rw [sq,← finrank_linearMap]
  exact (Nat.div_le_self _ _).trans (Submodule.finrank_le (ρ.layerAlgebra J).toSubmodule)

end GI.FiniteAlgebra.LinearRight
