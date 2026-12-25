module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Restrict

@[expose] public section

/-!
# Restriction of the rank-one and conjugation relations

The ambient relations can be checked before passing to the generated
subgroup. In particular, the membership witnesses in the rank-one
factorization all belong to that subgroup.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι)
    (h : D.Laws) (K : Subgroup G) (hn : D.N ≤ K) (hx : ∀ i, D.X i ≤ K)

include h hx

theorem restrict_laws : (D.restrict K hn).Laws where
  involutive := h.involutive
  sign := h.sign
  simple_pos := h.simple_pos
  H_le := subgroupOf_mono K h.H_le
  kernel n := h.kernel (subgroupOfEquivOfLe hn n)
  perm_neg n := h.perm_neg (subgroupOfEquivOfLe hn n)
  action n i := by
    apply map_injective K.subtype_injective
    rw [map_conjugate,D.map_restrict_X K hn hx,D.map_restrict_X K hn hx]
    exact h.action (subgroupOfEquivOfLe hn n) i
  stabilizer n := h.stabilizer (subgroupOfEquivOfLe hn n)
  flip := h.flip
  preserve := h.preserve
  support i j hj he := by
    apply (map_le_map_iff_of_injective K.subtype_injective).mp
    rw [Subgroup.map_commutator,D.map_restrict_X K hn hx,D.map_restrict_X K hn hx,
      D.map_restrict_rest K hn hx i]
    exact h.support i j hj he
  rank_one i x hm he := by
    obtain ⟨a,ha,t,ht,b,hb,heq⟩ := h.rank_one i x.val hm (fun heq => he (Subtype.ext heq))
    exact ⟨⟨a,hx i ha⟩,ha,⟨t,hn (h.H_le ht)⟩,ht,⟨b,hx i hb⟩,hb,Subtype.ext heq⟩

theorem restrict_B : (D.restrict K hn).B = D.B.subgroupOf K := by
  rw [B,D.restrict_U K hn hx,D.restrict_H,← subgroupOf_sup (D.U_le K hx) (h.H_le.trans hn)]
  rfl

omit h in
theorem restrict_generated
    (gen : Subgroup.closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = K) :
    (D.restrict K hn).Generated := by
  unfold Generated
  apply map_injective K.subtype_injective
  rw [Subgroup.map_top,range_subtype,MonoidHom.map_closure]
  refine Eq.trans (congrArg Subgroup.closure ?_) gen
  ext x
  constructor
  · rintro ⟨y,⟨i,hy⟩,rfl⟩
    exact ⟨i,hy⟩
  rintro ⟨i,hi⟩
  have hm : x ∈ K := hi.elim (fun ht => hx i ht) (fun ht => hx (D.neg i) ht)
  exact ⟨⟨x,hm⟩,⟨i,hi⟩,rfl⟩

omit h in
theorem restrict_disjoint (hd : Disjoint D.opposite D.U) :
    Disjoint (D.restrict K hn).opposite (D.restrict K hn).U := by
  rw [D.restrict_opposite K hn hx,D.restrict_U K hn hx]
  exact Subgroup.disjoint_def.mpr fun {_} hm hu => Subtype.ext
    (Subgroup.disjoint_def.mp hd (mem_subgroupOf.mp hm) (mem_subgroupOf.mp hu))

omit h in
theorem restrict_opposite_conj (g : K) (he : conjSub g.val D.U = D.opposite) :
    conjSub g (D.restrict K hn).U = (D.restrict K hn).opposite := by
  apply map_injective K.subtype_injective
  rw [map_conjugate,D.map_restrict_U K hn hx,D.map_restrict_opposite K hn hx]
  exact he

end GI.Geck.Bruhat.Datum
