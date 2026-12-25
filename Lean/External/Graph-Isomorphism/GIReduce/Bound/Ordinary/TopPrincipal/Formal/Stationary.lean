module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Descent
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SlotOrbit

@[expose] public section

/-!
# From a stationary representation to all transitions in its orbit

Use the actual transporter to identify each quotient with the one at
its orbit representative. Two products of actual maps then agree up to
a scalar by the slot composition law. It suffices to compare actions
at fixed representatives, with no independent moving-slot assumption.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Equiv

variable {F H I S : Type} [Field F] [Group H] {W : I → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)] (M : TensorMotion F W H)

namespace TensorMotion

def comap {K : Type} [Group K] (f : K →* H) : TensorMotion F W K where
  π := M.π.comp f
  lift g x := M.lift (f g) x
  one x v := by
    change M.move (f 1) v x = v x
    rw [map_one]
    exact M.one x v
  mul g h x := by
    change ∃ c : Fˣ, ∀ v, M.move (f (g*h)) v x = (c : F) • M.move (f h) (M.move (f g) v) x
    rw [map_mul]
    exact M.mul _ _ _

theorem move_surjective (g : H) : Function.Surjective (M.move g) :=
  ((Equiv.piCongrLeft' W (M.π g).symm).trans
    (Equiv.piCongrRight (fun i => (M.lift g i).toEquiv))).surjective

def changeTarget {i j k : I} (h : j = k) (f : W i ≃ₗ[F] W j) : W i ≃ₗ[F] W k := by
  subst k
  exact f

private theorem changeTarget_apply {i j k : I} (h : j = k) (f : W j ≃ₗ[F] W i)
    (v : ∀ x, W x) : changeTarget h f.symm (f (v j)) = v k := by
  subst k
  exact f.symm_apply_apply _

def identify (g : H) (x y : I) (h : M.π g x = y) : W x ≃ₗ[F] W y :=
  changeTarget h (M.lift g x).symm

theorem identify_apply (g : H) (x y : I) (h : M.π g x = y) (v : ∀ i, W i) :
    M.identify g x y h (M.move g v x) = v y :=
  changeTarget_apply h (M.lift g x) v

theorem move_mul (g h : H) (x : I) :
    ∃ c : Fˣ, ∀ v, M.move (g*h) v x = (c : F) • M.move h (M.move g v) x :=
  M.mul g h x

end TensorMotion

namespace SlotOrbit

variable {π : H →* Perm S} (O : SlotOrbit π) (ι : S → I)
    (hπ : ∀ g x, M.π g (ι x) = ι (π g x))

abbrev model (j : O.Rep) := W (ι (O.embed j))

def frame (j : O.Rep) (x : S) (hx : O.kind x = j) :
    W (ι x) ≃ₗ[F] W (ι (O.embed j)) :=
  M.identify (O.transport x) _ _ ((hπ _ _).trans
    (congrArg ι ((O.kind_target x).trans (congrArg O.embed hx))))

theorem frame_apply (j : O.Rep) (x : S) (hx : O.kind x = j) (v : ∀ i, W i) :
    frame M O ι hπ j x hx (M.move (O.transport x) v (ι x)) = v (ι (O.embed j)) :=
  M.identify_apply _ _ _ _ v

variable {A : O.Rep → Type} [∀ j, Group (A j)]
    (q : ∀ j, Fix π (O.embed j) →* A j)
    (R : ∀ j, Normalized F (A j) (W (ι (O.embed j))))

def Stationary : Prop :=
  ∀ j (u : Fix π (O.embed j)), ∃ c : Fˣ, ∀ v,
    M.move u.val v (ι (O.embed j)) =
      (c : F) • (R j).act (q j u) (v (ι (O.embed j)))

theorem transition_factor (hR : Stationary M O ι q R) (g : H) (x : S) :
    ∃ c : Fˣ, ∀ v, frame M O ι hπ (O.kind x) x rfl (M.move g v (ι x)) =
      (c : F) • (R (O.kind x)).act (q _ (O.transitions.step _ g x rfl))
        (frame M O ι hπ _ (π g x) (O.kind_stable g x) (v (ι (π g x)))) := by
  let u := O.transitions.step (O.kind x) g x rfl
  have he : u.val * O.transport x = O.transport (π g x) * g := by
    rw [show u.val = _ from O.step_val _ _ _ rfl,inv_mul_cancel_right]
  obtain ⟨a,ha⟩ := M.move_mul (O.transport (π g x)) g (ι x)
  obtain ⟨b,hb⟩ := M.move_mul u.val (O.transport x) (ι x)
  obtain ⟨c,hc⟩ := hR _ u
  rw [he] at hb
  refine ⟨a⁻¹*(b*c),fun v => ?_⟩
  obtain ⟨w,rfl⟩ := M.move_surjective (O.transport (π g x)) v
  have hw := congrArg (frame M O ι hπ (O.kind x) x rfl) ((ha w).symm.trans (hb w))
  rw [map_smul,map_smul,frame_apply,hc] at hw
  rw [frame_apply,Units.val_mul,Units.val_mul,mul_smul,mul_smul,← hw,← mul_smul,
    ← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

end SlotOrbit
end GI.Vector.Coordinates
