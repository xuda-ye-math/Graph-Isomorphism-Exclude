module

public import Isomorphism.LogSquared.CoordinateRAM.PointCoupleFinish

@[expose] public section

/-! # Reduce dispatch to one optional translated product in the ambient group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

variable (a : PointBoard) [Fintype a.I]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel a.A F V) {r n : ℕ} (h : LinearLayout a.A a.w a.u r a.p) (main : CFSG)
    (b : Basis (Fin n) F V) (v z : V)

variable (src : Source a.D M h a.s v z) (t : a.upper) (k j : a.ShortRow r)

variable (q : GeneratorCoset a.fixedGroup)
open Coupling

abbrev choicesAt :=
  Candidates a.D a.embedFixed (a.D.context M) v z t.val k j q

def projectAt : a.choicesAt M v z t k j q → Option (GeneratorCoset a.D.lifted.ambient)
  | none => none
  | some (p,b) =>
    b.map (shifted (product (eligible a.D (a.D.context M) v k).subtype
      (remainingMap a.D a.embedFixed k) (factors_commute a.D a.embedFixed (a.D.context M) v k))
      (tailAt a.D a.embedFixed (a.D.context M) v z t.val k j q p))

theorem projected_dispatch (d : a.choicesAt M v z t k j q) :
    (dispatch a.D a.embedFixed (a.D.context M) v z t.val k j q (a.undoFixed h) d).run
      (onAmbient a.D h a.s) = a.finishMeet h q (a.projectAt M v z t k j q d) := by
  rcases d with _ | ⟨p,b⟩
  · rfl
  exact a.join_one h q (a.projectAt M v z t k j q (some (p,b)))

def proposal : Option (GeneratorCoset a.D.lifted.ambient) :=
  let packets := GI.LogSquared.Positions.Mixed.Chart.installed a.D M h a.s v z (route a.D M h a.s v z src)
  a.projectAt M v z t k j q (inputs a.D M a.s v z packets t k j q)

theorem section_eq :
    a.sectionResult M h v z src t k j q =
      a.finishMeet h q (a.proposal M h v z src t k j q) :=
  a.projected_dispatch M h v z t k j q
    (inputs a.D M a.s v z (GI.LogSquared.Positions.Mixed.Chart.installed
      a.D M h a.s v z (route a.D M h a.s v z src)) t k j q)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
