module

public import GIReduce.LogSquared.Coordinates.FrameContract
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Orbit

@[expose] public section

/-! # The transporter stored by an orbit realizes its pulled frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose Module PiTensorProduct
open scoped TensorProduct

variable {F I G : Type} [Field F] [Group G] [DecidableEq I]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (M : TensorMotion F V G) (g : G)

variable {S : Type} {π : G →* Equiv.Perm S} (O : SlotOrbit π)
    (ι : S → I) (hπ : ∀ g x, M.π g (ι x) = ι (π g x))
    (small : I → Prop) (e : Subtype small ≃ S)
    (he : ∀ x : Subtype small, ι (e x) = x.val) (x : Subtype small)

omit [DecidableEq I] in
theorem frame_at (v : ∀ i, V i) :
    SlotOrbit.frames M O ι hπ small e he x (v x.val) =
      SlotOrbit.frame M O ι hπ _ (e x) rfl (v (ι (e x))) := by
  unfold SlotOrbit.frames
  generalize he x = h
  generalize x.val = y at h ⊢
  subst y
  rfl

theorem orbit_law
    (T : (⨂[F] i, V i) ≃ₗ[F] (⨂[F] i, V i))
    (ht : ∃ c : Fˣ, ∀ v, T v = (c : F) • M.operator (O.transport (e x)) v)
    (A : End F (V x.val)) :
    T.symm.conj (slot F V x.val A) = slot F V (ι (O.embed (O.kind (e x))))
      ((SlotOrbit.frames M O ι hπ small e he x).conj A) := by
  have h : M.π (O.transport (e x)) x.val = ι (O.embed (O.kind (e x))) :=
    (congrArg (M.π (O.transport (e x))) (he x).symm).trans
      ((hπ _ _).trans (congrArg ι (O.kind_target (e x))))
  rw [by_action M _ _ _ h A T ht]
  have hf := identify_unique M _ _ _ h (SlotOrbit.frames M O ι hπ small e he x)
    (fun v => (frame_at M O ι hπ small e he x _).trans
      (SlotOrbit.frame_apply M O ι hπ _ (e x) rfl v))
  rw [hf]

end GI.LogSquared.Coordinates.FrameScale
end
