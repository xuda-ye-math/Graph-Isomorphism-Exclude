module

public import GITheory.Vector.Affine.Principal.SummandIndex
public import GITheory.Vector.Affine.Principal.Index

@[expose] public section

/-!
# A decreasing parameter for imprimitive linear actions

Each restriction has index at least two. The subgroup index times
the new weight never exceeds the old weight, including a field step
that leaves the underlying vector space unchanged.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open Solvable

noncomputable def weight := finrank F V / finrank F (ρ.intertwiners ⊤)

theorem weight_le : ρ.weight ≤ finrank F V := Nat.div_le_self _ _

theorem weight_pos [Finite V] (h : IsField (ρ.intertwiners ⊤)) : 0 < ρ.weight := by
  classical
  let _ : Field (ρ.intertwiners ⊤) := h.toField
  have hn : Nontrivial V := by
    by_contra! ha
    have he : (0 : ρ.intertwiners ⊤) = 1 :=
      Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
    exact zero_ne_one he
  have : Finite (End F V) := Finite.of_injective (fun T : End F V => (T : V → V))
    LinearMap.coe_injective
  exact Nat.div_pos (dimension_le _) finrank_pos

theorem intertwiners_subgroup {H : Subgroup G} (τ : LinearRight F H V)
    (hτ : ∀ g, τ.act g = ρ.act g.val) :
    τ.intertwiners ⊤ = ρ.intertwiners H := by
  ext T
  rw [τ.intertwines_iff,ρ.intertwines_iff]
  simp only [hτ]
  exact ⟨fun h g hg => h ⟨g,hg⟩ (Subgroup.mem_top _), fun h g _ => h g.val g.property⟩

theorem weight_field [Finite G] [Finite V] {D : Subalgebra F (End F V)}
    (hd : ρ.Normalizes D) (hD : IsField D) (he : IsField (ρ.intertwiners ⊤))
    (hle : ρ.intertwiners ⊤ ≤ D) {H : Subgroup G} (hh : H = (ρ.fieldAction hd).ker)
    (τ : LinearRight F H V) (hτ : ∀ g, τ.act g = ρ.act g.val) :
    H.index * τ.weight ≤ ρ.weight := by
  have hi := ρ.field_index hd he hD hle
  rw [weight,weight,ρ.intertwiners_subgroup τ hτ,hh,ρ.descent hd hD hle]
  let _ : Field (ρ.intertwiners ⊤) := he.toField
  rw [Nat.le_div_iff_mul_le finrank_pos, Nat.mul_comm _ (_ / _), Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ hi).trans (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _)

theorem weight_part [Finite V] {B : Subalgebra F (End F V)} [Finite (Label B)]
    (h : ρ.Normalizes B) (b : Label B) (hs : ρ.Simple) (he : IsField (ρ.intertwiners ⊤))
    (hle : ρ.intertwiners ⊤ ≤ B) {H : Subgroup G} (hh : H = (ρ.onLabels h).stabilizer b)
    (τ : LinearRight F H (part b)) (hτ : ∀ g v, (τ.act g v).val = ρ.act g.val v.val) :
    H.index * τ.weight ≤ ρ.weight := by
  have hl := ρ.degree_part b hs hle τ hτ
  have hi := ρ.part_index h b hs
  rw [← hh] at hi
  let _ : Field (ρ.intertwiners ⊤) := he.toField
  exact (Nat.mul_div_le_mul_div_assoc _ _ _).trans
    ((Nat.div_le_div_right hi).trans (Nat.div_le_div_left hl finrank_pos))

end GI.FiniteAlgebra.LinearRight
