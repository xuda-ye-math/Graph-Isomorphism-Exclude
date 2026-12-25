module

public import GITheory.Group.Height.Outer.Geck.Diagram.Quotient.Basic

@[expose] public section

/-!
# The signed root action inside a subgroup containing all roots

The subgroup need not contain the full torus or all representatives.
Intersect both with the subgroup and keep their original permutation
action. The root labels and both signs of root groups are unchanged.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι)
    (h : D.ActionLaws) (K : Subgroup G) (hk : D.roots ≤ K)

def inside : Datum K ι where
  pos := D.pos
  neg := D.neg
  simple := ∅
  X i := (D.X i).subgroupOf K
  N := D.N.subgroupOf K
  H := D.H.subgroupOf K
  σ := D.σ.comp (K.subtype.subgroupComap D.N)
  rep i := False.elim i.property

include hk

theorem inside_map_X (i : ι) : ((D.inside K).X i).map K.subtype = D.X i :=
  map_subgroupOf_eq_of_le ((D.X_le_roots i).trans hk)

theorem inside_U : (D.inside K).U = D.U.subgroupOf K := by
  apply map_injective K.subtype_injective
  rw [map_subgroupOf_eq_of_le (D.U_le_roots.trans hk)]
  simp only [U,Subgroup.map_iSup,D.inside_map_X K hk]
  rfl

theorem inside_opposite : (D.inside K).opposite = D.opposite.subgroupOf K := by
  apply map_injective K.subtype_injective
  rw [map_subgroupOf_eq_of_le (D.opposite_le_roots.trans hk)]
  simp only [opposite,Subgroup.map_iSup,D.inside_map_X K hk]
  rfl

include h in
theorem inside_action : (D.inside K).ActionLaws := by
  refine ⟨h.involutive,h.sign,subgroupOf_mono K h.H_le,?_,?_,?_,?_⟩
  · exact fun n => h.kernel (K.subtype.subgroupComap D.N n)
  · exact fun n => h.perm_neg (K.subtype.subgroupComap D.N n)
  · intro n i
    apply map_injective K.subtype_injective
    rw [map_conjugate,D.inside_map_X K hk,D.inside_map_X K hk]
    exact h.action (K.subtype.subgroupComap D.N n) i
  exact fun n => h.stabilizer (K.subtype.subgroupComap D.N n)

theorem inside_disjoint (hd : Disjoint D.opposite D.U) :
    Disjoint (D.inside K).opposite (D.inside K).U := by
  rw [D.inside_opposite K hk,D.inside_U K hk]
  exact disjoint_def.mpr fun {_} hm hu => Subtype.ext
    (disjoint_def.mp hd (mem_subgroupOf.mp hm) (mem_subgroupOf.mp hu))

theorem inside_conjugate (g : K) (he : conjSub g.val D.U = D.opposite) :
    conjSub g (D.inside K).U = (D.inside K).opposite := by
  apply map_injective K.subtype_injective
  rw [map_conjugate,D.inside_U K hk,D.inside_opposite K hk,
    map_subgroupOf_eq_of_le (D.U_le_roots.trans hk),
    map_subgroupOf_eq_of_le (D.opposite_le_roots.trans hk)]
  exact he

omit hk in
theorem inside_generation : (⨆ i, (D.inside D.roots).X i) = ⊤ := by
  apply map_injective D.roots.subtype_injective
  rw [Subgroup.map_top,range_subtype]
  simp only [Subgroup.map_iSup,D.inside_map_X _ le_rfl]
  rfl

end GI.Geck.Bruhat.Datum
