module

public import GIReduce.LogSquared.Coordinates.Reordered
public import GIReduce.LogSquared.Coordinates.NativeFamily
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Order

@[expose] public section

/-! # Subset digits for the short alternating test and list offsets for extra lines -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)


namespace Physical

def lineDigit {E V : Type} [Field E] [AddCommGroup V] [Module E V] [DecidableEq E]
    (A : Option (LineTable E V)) (ne : Nonempty (choice A).I) : Digit (choice A).I := by
  cases A with
  | none => exact Digit.singleton () (fun _ => rfl)
  | some L =>
    change Nonempty (Fin L.forms.length) at ne
    exact { count := L.forms.length
            ne := ⟨Nat.ne_of_gt (Fin.pos (Classical.choice ne))⟩
            key := Equiv.refl _ }

variable (i : C.activeSlots) (h : compress C i)
abbrev count := let _ := C.factorEq i; (sample C i h).points.length
abbrev width := (alternatingSlot C i h).width

omit [Nontrivial N.V] in
theorem width_le : width C i h ≤ count C i h :=
  (alternatingSlot C i h).width_le.trans_eq (Nat.card_fin _)

def subset : Digit ((simpleSlots C).pieces i).I where
  count := (Binary.labels (count C i h) (width C i h)).length
  ne := ⟨(Binary.labels_nonempty _ _ (width_le C i h)).ne'⟩
  key := (Binary.labels_spec _ _).orderEquiv.trans (((simpleSlots C).optional i).read h).symm

def active : Digit ((simpleSlots C).pieces i).I := by
  classical
  exact if h : compress C i then subset C i h else
    Digit.singleton (((simpleSlots C).optional i).decode.symm (fun k => (h k).elim))
      (fun _ => (simpleSlots C).ext i (fun k => (h k).elim))

end Physical

end GI.LogSquared.Coordinates.Native
end
