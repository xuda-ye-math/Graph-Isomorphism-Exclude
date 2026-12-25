module

public import GIReduce.Bound.LogSquared.Central.Orbit
public import GIReduce.Vector.Affine.Principal.Regular

@[expose] public section

/-!
# One representative of each projective value

The orbit search takes place on the projected image but retains
a word in the original subgroup. Centralizing all retained lifts
is equivalent to centralizing the entire layer.
-/

set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra Subgroup Module
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)
open GI.Vector.Affine GI.Tables GI.Tables.Fixed
variable [Finite G] (J : Subgroup G)
    [DecidableEq (ρ.operators ≃ₗ[F] ρ.operators)]
    (l : List J) (m : ℕ)

def representatives := Sift.stages (SmallImage.regular (ρ.projected J)) 1 l m

variable (hl : listGroup l = ⊤) (hm : Nat.card (ρ.projected J).range ≤ m)

include hl hm in
theorem length : (representatives ρ J l m).length ≤ m := by
  have h := (SmallImage.length (ρ.projected J) l hl m hm).le.trans hm
  rwa [SmallImage.images,List.length_map] at h

include hl hm in
theorem covers (u : J) :
    ∃ v ∈ representatives ρ J l m, ρ.adjoint.left v.val = ρ.adjoint.left u.val := by
  obtain ⟨v,hv,he⟩ := List.mem_map.mp
    (SmallImage.full (ρ.projected J) l hl m hm ((ρ.projected J).rangeRestrict u))
  change 1 * (ρ.projected J).rangeRestrict v = _ at he
  rw [one_mul] at he
  exact ⟨v,hv,congrArg Subtype.val he⟩

include hl hm in
theorem centralizes (g : G)
    (h : ∀ v ∈ representatives ρ J l m,
      ρ.left g * ρ.left v.val = ρ.left v.val * ρ.left g) :
    ∀ u ∈ J, ρ.left g * ρ.left u = ρ.left u * ρ.left g := by
  intro u hu
  obtain ⟨v,hv,he⟩ := covers ρ J l m hl hm ⟨u,hu⟩
  have hz := (ρ.central_iff (v.val⁻¹*u)).mp (by rw [map_mul,map_inv,he,inv_mul_cancel]) g
  have ht := congrArg (ρ.left v.val * ·) hz
  rw [map_mul,map_inv,← mul_assoc, mul_inv_cancel_left,← mul_assoc,← h v hv,
    mul_assoc,mul_inv_cancel_left] at ht
  exact ht.symm

end GI.LogSquared.Central
