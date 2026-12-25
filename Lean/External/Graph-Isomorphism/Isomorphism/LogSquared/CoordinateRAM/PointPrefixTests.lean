module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixFields

@[expose] public section

/-! # Compare actual slots and evaluate the coset test in its original order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

variable {β : Type} {Δ : Formula.Context β} {e : β → α} {a : α → Deck}

namespace Input
variable (h : Input Γ a)
include h

theorem same {x y : ∀ i, (a i).A.Frame} (hx : FrameWord Γ a x) (hy : FrameWord Γ a y) :
    Num Γ (fun i => bit (x i = y i)) :=
  (Affine.Principal.equal_num hx hy).congr fun i =>
    congrArg bit (propext (h.sound i).unique.eq_iff)

theorem left_injective (i : α) : Function.Injective (a i).left := by
  intro x y e
  exact congrArg Prod.fst (h.service.faithful i e)

theorem equalMove {v w : ∀ i, (a i).G} (hv : MoveWord Γ a v) (hw : MoveWord Γ a w) :
    Num Γ (fun i => bit (v i = w i)) :=
  (Affine.Principal.equal_num hv hw).congr fun i =>
    congrArg bit (propext (((Codec.permutation _).injective.comp (h.left_injective i)).eq_iff))

theorem difference {x : ∀ i, (a i).A.Frame} (hx : FrameWord Γ a x) (fit : Fit a x)
    {v w : ∀ i, (a i).G} (hv : MoveWord Γ a v) (hw : MoveWord Γ a w) :
    Num Γ (fun i => bit ((a i).D.member (x i) ((v i)⁻¹ * w i) = true)) := by
  apply h.here.member x hx fit
  apply Word.congr (Scan.Table.mul (Scan.Table.inv hv h.service.width) hw h.service.width)
  intro i
  simp only [map_mul,map_inv]

theorem basic (x : ∀ i, (a i).A.Frame) (hx : FrameWord Γ a x) (fit : Fit a x)
    (j : ∀ i, Option (a i).I) (hj : EligibleMark Γ a j)
    (w : ∀ i, (a i).G) (hw : MoveWord Γ a w)
    (mem : ∀ i, w i ∈ (a i).D.reps (x i) (j i)) :
    Word Γ (fun i => Solvable.reply (a i).U (Prefix.atom (a i).A (a i).D (x i) (j i) (w i))) :=
  rectangle (fun i => (a i).U) (fun i => (a i).D.gens (x i) (j i)) w
    (fun i => (a i).D.reply (x i) (j i) (w i)) h.service.width
    (h.here.gens x hx fit j hj) hw (h.here.child x hx fit j hj w hw mem)

end Input

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
