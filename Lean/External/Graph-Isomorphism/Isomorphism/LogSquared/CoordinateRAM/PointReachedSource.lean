module

public import Isomorphism.LogSquared.CoordinateRAM.PointCoupleReader

@[expose] public section

/-! # Eliminate both routing guards on a reached representative and section -/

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

variable (ht : t ∈ a.representatives) (hq : q ∈ (a.cutRow h k).branches j)

abbrev bundleAt := src t ht k j q hq

abbrev spanAt := (a.bundleAt M h v z src t k j q ht hq).span.answer

def suppliedAt :=
  GI.LogSquared.Positions.Mixed.Chart.unpack a.D a.embedFixed (a.D.context M) v z
    (GI.LogSquared.Positions.Mixed.Chart.ones a.D (a.D.context M) v)
    t.val k j q (a.D.pulled M).disjoint (a.bundleAt M h v z src t k j q ht hq)

theorem routed :
    route a.D M h a.s v z src t k j q = a.suppliedAt M h v z src t k j q ht hq := by
  have t' : t ∈ liveNames a.D h a.s := ht
  have q' : q ∈ liveBranches a.D h a.s k j := hq
  rw [GI.LogSquared.Positions.Mixed.Chart.route,dite_eq_left t',dite_eq_left q']
  rfl

def chosenAt : a.choicesAt M v z t k j q :=
  compute a.D a.embedFixed (a.D.context M) v z t.val k j q
    (supplyPacket a.D a.embedFixed (a.D.context M) v z t.val k j q h a.s
      (a.suppliedAt M h v z src t k j q ht hq))

theorem proposal_eq : a.proposal M h v z src t k j q =
    a.projectAt M v z t k j q (a.chosenAt M h v z src t k j q ht hq) := by
  unfold proposal inputs GI.LogSquared.Positions.Mixed.Chart.installed
  dsimp only
  rw [a.routed M h v z src t k j q ht hq]
  rfl

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
