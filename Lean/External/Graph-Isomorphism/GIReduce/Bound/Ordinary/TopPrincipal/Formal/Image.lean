module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Letters

@[expose] public section

/-!
# The actual image in a mixed wreath product

A transition is indexed by the destination slot. The base function
uses the inverse slot permutation to recover this destination. All
retained atom actions are read on the same group, so no independence
of the actual image is assumed.
-/

namespace GI.Vector.Coordinates.Table

open Equiv GI.Position.Batches.Mixed

variable {G S τ β : Type} [Group G] {B : β → Type} [∀ b, Fintype (B b)]

structure Shift (H : Type) [Group H] (L : Table G S τ B) where
  π : H →* Perm S
  preserves : ∀ g x, L.kind (π g x) = L.kind x
  step : H → S → G
  mem : ∀ g x, step g x ∈ L.groups (L.kind x)
  mul : ∀ g h x, step (g*h) x = step g (π h x) * step h x

namespace Shift

variable {H : Type} [Group H] {L : Table G S τ B} (D : L.Shift H)

theorem one (x : S) : D.step 1 x = 1 := by
  have he := D.mul 1 1 x
  rw [map_one,Perm.one_apply,one_mul] at he
  exact (mul_right_cancel ((one_mul _).trans he)).symm

def restrict {K : Type} [Group K] (f : K →* H) : L.Shift K where
  π := D.π.comp f
  preserves g := D.preserves (f g)
  step g := D.step (f g)
  mem g := D.mem (f g)
  mul g h x := by rw [map_mul]; exact D.mul _ _ _

variable [∀ b, DecidableEq (B b)] (a : ∀ b, H →* alternatingGroup (B b))

def rows : H →* Perm (S ⊕ (Σ b, B b)) :=
  (Perm.sumCongrHom _ _).comp (D.π.prod ((Perm.sigmaCongrRightHom B).comp
    (MonoidHom.pi fun b => (alternatingGroup (B b)).subtype.comp (a b))))

def base (g : H) : S ⊕ (Σ b, B b) → G :=
  Sum.elim (fun x => D.step g ((D.π g)⁻¹ x)) (fun _ => 1)

def wreath : H →* Wreath G (S ⊕ (Σ b, B b)) where
  toFun g := ⟨D.base g,D.rows a g⟩
  map_one' := by
    refine Wreath.ext (funext fun x => ?_) (map_one (D.rows a))
    cases x with
    | inl => exact D.one _
    | inr => rfl
  map_mul' g h := by
    refine Wreath.ext (funext fun x => ?_) (map_mul (D.rows a) g h)
    cases x with
    | inl s =>
      change D.step (g*h) ((D.π (g*h))⁻¹ s) =
        D.step g ((D.π g)⁻¹ s) * D.step h ((D.π h)⁻¹ ((D.π g)⁻¹ s))
      rw [D.mul,map_mul,mul_inv_rev,Perm.mul_apply,Perm.inv_def,Equiv.apply_symm_apply]
    | inr => exact (one_mul _).symm

variable [Fintype S] [DecidableEq S] [DecidableEq τ] [Fintype β] [DecidableEq β]

theorem ambient (g : H) : D.wreath a g ∈ L.layout.ambient := by
  have he : ∀ x, L.layout.color ((D.wreath a g).outer x) = L.layout.color x := by
    rintro (x | ⟨b,x⟩)
    · exact congrArg Sum.inl (D.preserves g x)
    · rfl
  refine (L.layout.ambient_iff _).mpr ⟨he,?_,?_⟩
  · rintro (x | ⟨b,x⟩)
    · have h := D.preserves g ((D.π g)⁻¹ x)
      rw [Perm.inv_def,Equiv.apply_symm_apply] at h
      change D.step g ((D.π g)⁻¹ x) ∈ L.groups (L.kind x)
      rw [h]
      exact D.mem _ _
    · exact Subgroup.one_mem _
  rintro (i | b) hi
  · contradiction
  rw [mask,Perm.sign_ofSubtype]
  refine (Perm.sign_eq_sign_of_equiv (a b g).val _ (L.atomEquiv b) ?_).symm.trans
    (Perm.mem_alternatingGroup.mp (a b g).property)
  exact fun _ => Subtype.ext rfl

def actual : H →* L.layout.ambient :=
  (D.wreath a).codRestrict L.layout.ambient (D.ambient a)

theorem projection_actual (g : H) (b : β) : L.projection b (D.actual a g) = a b g := by
  refine Subtype.ext (Perm.ext fun x => ?_)
  change (L.atomEquiv b).symm ((L.restrict b (D.actual a g)).val (L.atomEquiv b x)) =
    (a b g).val x
  exact (L.atomEquiv b).symm_apply_apply ((a b g).val x)

theorem slot_actual (g : H) (x : S) :
    L.layout.smallPermutation (D.actual a g) (L.slotEquiv.symm x) =
      L.slotEquiv.symm (D.π g x) := rfl

theorem step_actual (g : H) (x : S) :
    L.layout.sourceBase (D.actual a g) (L.slotEquiv.symm x) = D.step g x := by
  change D.step g ((D.π g)⁻¹ (D.π g x)) = _
  rw [Perm.inv_def,Equiv.symm_apply_apply]

end Shift
end GI.Vector.Coordinates.Table
