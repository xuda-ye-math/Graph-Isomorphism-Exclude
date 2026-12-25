module

public import Isomorphism.LogSquared.CoordinateRAM.PointPlainRanks
public import Isomorphism.LogSquared.CoordinateRAM.PointConjugation

@[expose] public section

/-! # The transported loop is the quotient of the two projected rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical


variable (a : Whole C c main O)
abbrev localStep (t : R.atBlock c main O (.inr a)) :=
  O.transitions.step (O.kind a.val) t.val.val.val a.val rfl

theorem plain_product (t : R.atBlock c main O (.inr a))
    (k l : Fin (localValues R c main O (.inr a)).length) :
    checks R c main O (.inr a) t k l ↔
      innerAction (C.movingAut_full (primary c main O a))
        (((factorRows c main (primary c main O a)).get (plainRank R c main O a k))⁻¹ *
        (factorRows c main (primary c main O a)).get (plainRank R c main O a l)) =
      (C.movingAut (primary c main O a)).rangeRestrict (localStep R c main O a t) := by
  have h1 := plain_projection R c main O a k
  have h2 := plain_projection R c main O a l
  dsimp only [checks, Native.Row.localRead, Native.Row.localInstance, Native.Row.Local, Sum.elim,
    Native.Row.WholeGroup,localLimit,localKind,primary,forgetLocal,groupAt] at h1 h2 ⊢
  have hy : (R.wholeRead c main O a t).val =
      (C.movingAut (primary c main O a)).rangeRestrict (localStep R c main O a t) := rfl
  with_reducible_and_instances
    refine Iff.trans ?_ (show _ ↔ _ from Iff.of_eq (congrArg (fun z => _ = z) hy))
    have v := innerEquation (C.movingAut_full (primary c main O a))
      (U := Native.restriction C (primary c main O a) O) _ (R.wholeRead c main O a t) _ _ _ h1 h2
    refine Iff.trans ?_ v
    apply iff_of_eq
    refine congrArg₂ Eq ?_ rfl
    refine congrArg₂ (fun (f : ↥(Native.restriction C (primary c main O a) O) → _ → _) x =>
      f x (R.wholeRead c main O a t)) ?_ rfl
    with_unfolding_all rfl

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
