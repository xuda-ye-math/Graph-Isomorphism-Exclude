module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Lifts

@[expose] public section

/-!
# The encoded slot action and equivariance of the projections
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful Subgroup

variable {H G Q I : Type} [Group H] [Group G] [Group Q] {n : ℕ} {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H} (h : C.Cut q π e N)

variable [DecidableEq I] (L : C.Layout)

namespace Layout

def number : H →* Perm C.slotCount :=
  C.slotIndex.permCongrHom.toMonoidHom.comp L.slots

theorem number_apply (g : H) (i : Option I) :
    L.number g (C.slotIndex i) = C.slotIndex (L.slots g i) :=
  congrArg (C.slotIndex ∘ L.slots g) (C.slotIndex.symm_apply_apply i)

theorem number_symm (g : H) (i : Fin C.slotCount) :
    C.slotIndex.symm (L.number g i) = L.slots g (C.slotIndex.symm i) := by
  apply C.slotIndex.injective
  rw [C.slotIndex.apply_symm_apply,← L.number_apply,C.slotIndex.apply_symm_apply]

theorem number_trivial : C.top.ker ≤ L.number.ker := by
  intro g hg
  change C.slotIndex.permCongrHom (L.slots g) = 1
  rw [show L.slots g = 1 from L.trivial hg,map_one]

theorem number_moves (g : H) (y : Fin n) :
    C.slotIndex (L.owner (C.view.ρ.toPerm g y)) = L.number g (C.slotIndex (L.owner y)) := by
  rw [L.equivariant,L.number_apply]

end Layout

namespace Cut

variable (hl : L.Linked h.toValid)
    {P : Type} [Group P] (f : H →* P) (hf : f.ker = listGroup N)

include hl

theorem conjugate (g : H) (x y : C.top.ker) (hy : y.val = g*x.val*g⁻¹) (a : Option I) :
    h.factor f hf (L.slots g a) y = f g * h.factor f hf a x * (f g)⁻¹ := by
  have he : y = MulAut.conjNormal g x := Subtype.ext (hy.trans (MulAut.conjNormal_apply g x).symm)
  subst y
  cases a with
  | none =>
    rw [L.fixed]
    change 1 = f g * 1 * (f g)⁻¹
    rw [mul_one,mul_inv_cancel]
  | some i =>
    cases hslot : L.slots g (some i) with
    | none => exact (Option.some_ne_none i ((L.slots g).injective
        (hslot.trans (L.fixed g).symm))).elim
    | some j =>
      rw [← h.factor_lift,← h.factor_lift,← map_inv,← map_mul,← map_mul]
      apply h.follows f hf
      rw [map_mul,map_mul,map_inv]
      exact hl.conjugate g x i j hslot

theorem pointwise (a : Option I) (x : C.top.ker)
    (hx : ∀ y, L.owner y = a → C.view.ρ.toPerm x.val y = y) :
    h.factor f hf a x = 1 := by
  cases a with
  | none => rfl
  | some i =>
    rw [← map_one f]
    apply h.follows f hf
    change q (C.clip (Direct.singleton i) x.val) = q 1
    rw [h.toValid.clip_entry,hl.pointwise i x hx,map_one,map_one]

end Cut

end GI.Abelian.Preliminary.Cover.Chart
