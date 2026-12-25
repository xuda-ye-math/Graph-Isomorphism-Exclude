module

public import Isomorphism.LogSquared.FrameRAM.GradeValues

@[expose] public section

/-! # Identify the actual ticket with the computed quotient and its two endpoints -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
namespace Powers.Window
open Blocks Blocks.Sections
variable {p : ℕ} [Fact p.Prime] {A V : Type} [Ring A] [AddCommGroup V]
    [Algebra (ZMod p) A] [Module (ZMod p) V] [Module A V] [IsScalarTower (ZMod p) A V]
    (w : Window p A V)

variable {G : Type} [Group G] [FiniteDimensional (ZMod p) V]
    {U : Blocks.Sections.Cover A (ZMod p) G V} {y : V} (t : U.Ticket w.x y)

abbrev atTicket : Window p A V := {w with depth := t.depth}

abbrev width := (explicitBasis (w.atTicket t).quotient (w.atTicket t).ambient
  (w.atTicket t).spaceRows (w.atTicket t).space_span).1

abbrev inputBasis : Basis (Fin (w.width t)) (ZMod p) t.input.W :=
  (w.atTicket t).basis

abbrev rowsAt : List t.input.W := (w.atTicket t).bandRows

theorem rowsAt_span :
    rowSpan (ZMod p) (w.rowsAt t) = t.input.band.restrictScalars (ZMod p) :=
  (w.atTicket t).bandRows_span

theorem point_eq :
    (w.atTicket t).project w.x =
      (show (w.atTicket t).ambient from t.input.point).val := rfl

theorem target_eq :
    (w.atTicket t).project (U.act t.coset.rep⁻¹ y) =
      (show (w.atTicket t).ambient from t.input.target).val := rfl

abbrev representative (v : t.input.W) := (w.atTicket t).raise v

theorem motion (g : Tail.group t.coset) (v : t.input.W) :
    (w.atTicket t).project (U.act g.val (w.representative t v)) =
      (show (w.atTicket t).ambient from t.input.action.act g v).val := by
  let a := w.atTicket t
  change a.low.mkQ (U.act g.val (a.raise v)) =
    U.down (U.stable_stage (t.depth+1)) g.val (show a.ambient from v).val
  rw [← U.down_mk (U.stable_stage (t.depth+1))]
  exact congrArg (U.down (U.stable_stage (t.depth+1)) g.val) (a.projected v)

theorem scalar (g : A) (v : t.input.W) :
    (w.atTicket t).project (g • w.representative t v) =
      (show (w.atTicket t).ambient from g • v).val := by
  let a := w.atTicket t
  change a.low.mkQ (g • a.raise v) = g • (show V ⧸ a.low from (show a.ambient from v).val)
  rw [map_smul]
  exact congrArg (fun z : V ⧸ a.low => g • z) (a.projected v)

end Powers.Window

end GI.LogSquared.FrameRAM
end
