module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Pointwise

@[expose] public section

/-!
# Conjugation of individual clipped components

A singleton mask in one copy is empty in the other. The denotation
of the latter is the identity, independently of any invisible action.
-/

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Faithful Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (C : Cover.Chart H Q I n) (π : G →* Q)
    (e : π.ker ≃* (∀ i, K i)) (h : C.Valid q π e)
    (hw : listGroup C.roots = π.ker.comap q)
    [DecidableEq I] (L : C.Layout) (h0 : C.view.ρ.toPerm = H.subtype)
    (hl : L.Linked h)

local notation "D" => chart q C π hw
local notation "M" => layout q C π h.top hw L h0
local notation "V" => valid q C π e h hw

include h in
omit [DecidableEq I] in
theorem empty_clip (x : C.top.ker) : q (C.clip (fun _ => false) x.val) = 1 := by
  have hx : π (q x.val) = 1 := (DFunLike.congr_fun h.top _).symm.trans
    (show C.top x.val = 1 from x.property)
  obtain ⟨a,ha,he⟩ := h.clip (fun _ => false) x.val hx
  have he' : a = 1 := by
    apply e.injective
    funext i
    rw [he,map_one]
    rfl
  rw [← ha,he']
  rfl

include h in
theorem left_clip (i : I) (x : (D).top.ker) :
    (denote q π ((D).clip (Direct.singleton (.inl i)) x.val)).val =
      (q (C.clip (Direct.singleton i) (first q π x.val)),1) := by
  have he : Direct.singleton (Sum.inl (β := I) i) ∘ Sum.inl = Direct.singleton i := by
    funext j
    simp [Direct.singleton]
  have hf : Direct.singleton (Sum.inl (β := I) i) ∘ Sum.inr = fun _ => false := by
    funext j
    simp [Direct.singleton]
  rw [denote_clip q C π e h hw _ _ (lift_top q C π e h hw x),he,hf]
  exact Prod.ext rfl (empty_clip q C π e h (secondRoot q C π e h hw x))

include h in
theorem right_clip (i : I) (x : (D).top.ker) :
    (denote q π ((D).clip (Direct.singleton (.inr i)) x.val)).val =
      (1,q (C.clip (Direct.singleton i) (second q π x.val))) := by
  have he : Direct.singleton (Sum.inr (α := I) i) ∘ Sum.inr = Direct.singleton i := by
    funext j
    simp [Direct.singleton]
  have hf : Direct.singleton (Sum.inr (α := I) i) ∘ Sum.inl = fun _ => false := by
    funext j
    simp [Direct.singleton]
  rw [denote_clip q C π e h hw _ _ (lift_top q C π e h hw x),he,hf]
  exact Prod.ext (empty_clip q C π e h (firstRoot q C π hw x)) rfl

include hl in
theorem conjugate (g : Paired.carrier q π.ker) (x : (D).top.ker) (i j : I ⊕ I)
    (hs : (M).slots g (some i) = some j) :
    denote q π ((D).clip (Direct.singleton j) (MulAut.conjNormal g x).val) =
      denote q π g * denote q π ((D).clip (Direct.singleton i) x.val) * (denote q π g)⁻¹ := by
  apply Subtype.ext
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
  change slots C L (first q π g) (some i) = some j at hs
  cases i with
  | inl i =>
    have he : Sum.inl (β := I) (rowAction C L (first q π g) i) = j := Option.some.inj hs
    subst j
    let v := firstRoot q C π hw x
    have ev : first q π (MulAut.conjNormal g x).val =
        (MulAut.conjNormal (first q π g) v).val := by
      rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv,MulAut.conjNormal_apply]
      rfl
    rw [left_clip q C π e h hw,left_clip q C π e h hw,ev]
    exact Prod.ext (hl.conjugate _ v _ _ (row_apply C L (first q π g) i))
      (by simp)
  | inr i =>
    have he : Sum.inr (α := I) (rowAction C L (first q π g) i) = j := Option.some.inj hs
    subst j
    let v := secondRoot q C π e h hw x
    have ev : second q π (MulAut.conjNormal g x).val =
        (MulAut.conjNormal (second q π g) v).val := by
      rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv,MulAut.conjNormal_apply]
      rfl
    have hy : L.slots (second q π g) (some i) = some (rowAction C L (first q π g) i) := by
      rw [← same_slots q C π h.top L g]
      exact row_apply C L _ _
    rw [right_clip q C π e h hw,right_clip q C π e h hw,ev]
    exact Prod.ext (by simp) (hl.conjugate _ v _ _ hy)

include hl in
theorem linked : (M).Linked V where
  pointwise := pointwise q C π e h hw L h0 hl
  conjugate := conjugate q C π e h hw L h0 hl

end GI.Abelian.Preliminary.GeneralPair
