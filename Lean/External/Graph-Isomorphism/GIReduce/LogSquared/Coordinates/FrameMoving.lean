module

public import GIReduce.LogSquared.Coordinates.FrameSource
public import GIReduce.LogSquared.Coordinates.FrameTransfer

@[expose] public section

/-! # One scale per slot suffices for every moving coefficient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates GI.Position.Batches.Mixed Module

variable {F G X ι I : Type} [Field F] [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (D : Slots F Y W) (g : Y.ambient) (x : Subtype D.small)

variable {n : I → ℕ} {m : Subtype D.small → ℕ}
    (B : ∀ i, Basis (Fin (n i)) F (W i))
    (C : ∀ y : Subtype D.small, Basis (Fin (m y)) F (Y.Small D.U (D.rows y)))

def slotWeight (i : I) : Fˣ :=
  if h : D.small i then firstWeight (B i) (C ⟨i,h⟩) (D.frame ⟨i,h⟩) else 1

theorem slotWeight_small :
    slotWeight D B C x.val = firstWeight (B x.val) (C x) (D.frame x) := by
  rw [slotWeight,dite_eq_left x.property]

theorem moving_entry (r : Fin (n x.val)) (s : Fin (n (D.extension.π g x.val))) :
    (motion D.extension (slotWeight D B C)).localMatrix B g x.val r s =
      let y := sourceSlot D g x
      ((firstWeight (B y.val) (C y) (D.frame y) /
        firstWeight (B x.val) (C x) (D.frame x) : Fˣ) : F) *
      (B x.val).repr ((D.frame x).symm (localStep D g x (D.frame y (B y.val s)))) r := by
  rw [local_entry, ratio, slotWeight_small D x, slotWeight_small D (sourceSlot D g x)]
  exact congrArg (fun v => _ * (B x.val).repr v r) (lift_apply D g x (B _ s))

end GI.LogSquared.Coordinates.FrameScale
end
