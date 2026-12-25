module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Comparison
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Stationary

@[expose] public section

/-!
# Transport stationary actions back to copies before restricting the group
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
namespace CopyAction

variable {H X : Type} [Group H] {U : X → Type} [∀ x, AddCommGroup (U x)]
    [∀ x, Module E (U x)] (M : TensorMotion E U H) (O : SlotOrbit M.π)
    {A : O.Rep → Type} [∀ j, Group (A j)]
    (q : ∀ j, SlotOrbit.Fix M.π (O.embed j) →* A j)
    (R : ∀ j, Normalized E (A j) (U (O.embed j)))

def atCopy (x : X) : Normalized E (A (O.kind x)) (U x) :=
  (R (O.kind x)).reframe (SlotOrbit.frame M O id (fun _ _ => rfl) (O.kind x) x rfl)

theorem atCopy_factor (hR : SlotOrbit.Stationary M O id q R)
    (x : X) (g : SlotOrbit.Fix M.π x) :
    ∃ c : Eˣ, ∀ v, M.move g.val v x =
      (c : E) • (atCopy M O R x).act (q _ (O.transitions.step _ g.val x rfl)) (v x) := by
  obtain ⟨c,hc⟩ := SlotOrbit.transition_factor M O id (fun _ _ => rfl) q R hR g.val x
  let e := SlotOrbit.frame M O id (fun _ _ => rfl) (O.kind x) x rfl
  refine ⟨c,fun v => e.injective ?_⟩
  rw [map_smul,atCopy,Normalized.reframe_apply]
  have h (y : X) (hy : O.kind y = O.kind x) (he : y = x) :
      SlotOrbit.frame M O id (fun _ _ => rfl) _ y hy (v y) = e (v x) := by
    subst y
    rfl
  have he := h _ (O.kind_stable g.val x) ((SlotOrbit.mem_fix _ _ _).mp g.property)
  exact (hc v).trans (congrArg (fun z => (c : E) • (R (O.kind x)).act
    (q _ (O.transitions.step _ g.val x rfl)) z) he)

theorem atCopy_inverse (hR : SlotOrbit.Stationary M O id q R)
    (x : X) (g : SlotOrbit.Fix M.π x) (f : U x ≃ₗ[E] U x)
    (hf : ∀ v, f (v x) = M.move g.val v x) :
    ∃ c : Eˣ, ∀ w, (atCopy M O R x).act (q _ (O.transitions.step _ g.val x rfl)) w =
      (c : E) • f w := by
  classical
  obtain ⟨u,hu⟩ := atCopy_factor M O q R hR x g
  refine ⟨u⁻¹,fun w => ?_⟩
  let v := Function.update (fun j => (0 : U j)) x w
  have hv : v x = w := Function.update_self ..
  rw [← hv,hf,hu,← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

end CopyAction
end

end GI.LogSquared.Coordinates

