module

public import GIReduce.LogSquared.Positions.TreeDualImageScan

@[expose] public section

/-!
# One translated job per visited coset of the actual active image
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.LogSquared.Coordinates
open Module Function
variable {p d M : ℕ} [Fact p.Prime] {G α : Type} [Group G]
    (j : Cyclic (ZMod p) G d α) {I : Type} [Fintype I]
    {T : I → Type} [∀ i, Group (T i)] (f : ∀ i, j.H →* T i)


def Scan.branch (a : Scan j f M) (g : j.H) :
    Cyclic (ZMod p) (terminalGroup f) d (translates j f g) where
  H := terminalGroup f
  incl := MonoidHom.id _
  injective := injective_id
  seeds := a.seeds
  F := j.F
  V := j.V
  C := j.C
  task := onKernel j.task (terminalGroup f)
  x := j.x
  y := (j.task.move g 1).symm j.y
  size := j.size
  restore := id

variable {r W u m : ℕ} {Z : Type} (l : Level p r W u Z α m) (i : l.round.index)

local notation "request" => l.round.task i
local notation "projection" => actual (childRead l.pieces (l.round.task i))

abbrev Level.search := Scan request projection (65*u)

variable [Fintype Z]
def Level.enumerate : l.search i := by
  classical
  let _ : ∀ o, Fintype (l.B o).G := fun _ => Fintype.ofFinite _
  let _ : ∀ a, Fintype (l.pieces a).tag.pair.position := fun a => (l.pieces a).tag.pair.table
  let _ : ∀ a, Fintype (childRead l.pieces request a).range := fun _ => Fintype.ofFinite _
  let ambient := pairDomain l.data (fun a => ↥(l.pieces a).tag.pair.position)
  let D := Cut.faithfulDomain (request).incl (request).injective ambient
  exact scanActive request projection D
    (fun a => Nat.clog 2 (Nat.card (childRead l.pieces request a).range))
    (fun _ => Nat.le_pow_clog (by decide) _) (l.valid i).2.2.2.2.2.1

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

