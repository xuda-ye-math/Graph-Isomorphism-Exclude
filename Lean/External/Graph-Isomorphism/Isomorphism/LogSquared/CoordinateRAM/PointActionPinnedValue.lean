module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionPinnedMove
public import Isomorphism.LogSquared.CoordinateRAM.PointActionCarriedValue

@[expose] public section

/-! # Extract an exact retained coefficient in the original quotient basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
    [Fintype (Whole C c main (orbits C))] {n : ℕ}
    (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (f : PolarFacts) (hd : N.dimension ≤ n)
    (x : (joined C c main).W a × (joined C c main).W a)

open Native.PreSource

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart


open GI.Vector.Coordinates.Decompose.Effective
variable {l : List (C.activeSlots ⊕ C.otherSlots)} (hl : Listing l)


open GI.Vector.Coordinates

variable (g : Element (board C c main a hs)) (j : (Native.original C c main a).Big)

abbrev retainedValue (r s : Fin (activeWidth C c main a j.val)) :=
  (activeBasis C c main a j.val).repr
    (((Native.original C c main a).bigAction j).act (lettersAt C c main a hs g j)
      (activeBasis C c main a j.val s)) r

theorem rowRetained (hx : ¬movable C c main a (.inl j.val)) :
    let z := rowGrid C c main a hs hl g
    ∀ (r : Fin (z.width (.inl j.val))) (s : Fin (z.width (z.origin (.inl j.val)))),
      ∃ u v : Fin (activeWidth C c main a j.val), u.val = r.val ∧ v.val = s.val ∧
        z.value (.inl j.val) r s = retainedValue C c main a hs g j u v := by
  intro z r s
  have he := rowFixed C c main a hs hl g _ hx
  have w := TensorEntry.eval_fixed z.M z.active z.g (.inl j.val) he
    ((Native.atLarge C c main a j).act (lettersAt C c main a hs g j))
    (retainedMove C c main a hs hl g j hx) r s
  have hk := (Native.refined C c main).keep j.val ((Native.original C c main a).compressed j)
  have e := surviving_cell C c main a j.val hk
  let t := Fin.cast (congrArg z.width he) s
  refine ⟨Fin.cast (congrArg Sigma.fst e) r, Fin.cast (congrArg Sigma.fst e) t, rfl, rfl, w.trans ?_⟩
  exact TensorEntry.carried_value (Native.identify C j.val c main a hk) (activeBasis C c main a j.val)
    (slotCell C c main a (.inl j.val)) e ((Native.original C c main a).bigAction j)
    (lettersAt C c main a hs g j) r t

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
