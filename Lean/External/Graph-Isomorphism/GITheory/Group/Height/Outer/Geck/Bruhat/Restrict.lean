module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Conjugation

@[expose] public section

/-!
# Passing from the ambient matrix group to a subgroup

Containment of the representatives gives a permutation action inside
the subgroup. If all the root groups lie there too, restriction
preserves the positive, negative and remaining root groups.
-/

namespace GI.Geck.Bruhat

open Subgroup

variable {G ι : Type*} [Group G]

theorem map_conjugate {L : Type*} [Group L] (f : G →* L) (g : G) (A : Subgroup G) :
    (conjSub g A).map f = conjSub (f g) (A.map f) := by
  have he : f.comp (MulAut.conj g).toMonoidHom =
      (MulAut.conj (f g)).toMonoidHom.comp f := by
    ext x
    change f (g*x*g⁻¹) = f g * f x * (f g)⁻¹
    rw [map_mul,map_mul,map_inv]
  rw [conjSub,conjSub,Subgroup.map_map,Subgroup.map_map,he]

namespace Datum

variable (D : Datum G ι) (K : Subgroup G) (hn : D.N ≤ K)

def restrict : Datum K ι where
  pos := D.pos
  neg := D.neg
  simple := D.simple
  X i := (D.X i).subgroupOf K
  N := D.N.subgroupOf K
  H := D.H.subgroupOf K
  σ := D.σ.comp (subgroupOfEquivOfLe hn).toMonoidHom
  rep i := (subgroupOfEquivOfLe hn).symm (D.rep i)

theorem restrict_X (i : ι) : (D.restrict K hn).X i = (D.X i).subgroupOf K := rfl

theorem restrict_H : (D.restrict K hn).H = D.H.subgroupOf K := rfl

theorem restrict_N : (D.restrict K hn).N = D.N.subgroupOf K := rfl

theorem restrict_rep (i : D.simple) : ((D.restrict K hn).rep i).val.val = (D.rep i).val := rfl

theorem restrict_permutation (i : D.simple) :
    (D.restrict K hn).σ ((D.restrict K hn).rep i) = D.σ (D.rep i) := rfl

variable (hx : ∀ i, D.X i ≤ K)
include hx

theorem U_le : D.U ≤ K := iSup_le fun i => iSup_le fun _ => hx i

theorem opposite_le : D.opposite ≤ K := iSup_le fun i => iSup_le fun _ => hx i

theorem map_restrict_X (i : ι) : ((D.restrict K hn).X i).map K.subtype = D.X i :=
  map_subgroupOf_eq_of_le (hx i)

theorem map_restrict_U : (D.restrict K hn).U.map K.subtype = D.U := by
  simp only [U,Subgroup.map_iSup,D.map_restrict_X K hn hx]
  rfl

theorem map_restrict_opposite : (D.restrict K hn).opposite.map K.subtype = D.opposite := by
  simp only [opposite,Subgroup.map_iSup,D.map_restrict_X K hn hx]
  rfl

theorem map_restrict_rest (i : D.simple) :
    ((D.restrict K hn).rest i).map K.subtype = D.rest i := by
  simp only [rest,Subgroup.map_iSup,D.map_restrict_X K hn hx]
  rfl

theorem restrict_U : (D.restrict K hn).U = D.U.subgroupOf K := by
  apply map_injective K.subtype_injective
  rw [D.map_restrict_U K hn hx,map_subgroupOf_eq_of_le (D.U_le K hx)]

theorem restrict_opposite : (D.restrict K hn).opposite = D.opposite.subgroupOf K := by
  apply map_injective K.subtype_injective
  rw [D.map_restrict_opposite K hn hx,map_subgroupOf_eq_of_le (D.opposite_le K hx)]

end Datum
end GI.Geck.Bruhat
