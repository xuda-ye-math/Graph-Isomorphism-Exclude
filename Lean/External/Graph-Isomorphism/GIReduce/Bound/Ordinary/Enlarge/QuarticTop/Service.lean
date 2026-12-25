module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Affine
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Local
public import GIReduce.Vector.Affine.Quartic.Ticket

@[expose] public section

/-!
# Confined top equations on every exact frame

The same prices cover the original frame and any exact duplicate.
A single table algorithm serves the nonprincipal branch, the final
homogeneous coordinates and the grid on the original module.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

namespace GI.Faithful.Ordinary.Frame.Quartic.Top

open GI.Bound GI.Tables GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.Elementary.Completion
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d} {r : Rates}

/-- Use the same two packet allowances as the short top service. -/
def makeRules (r : Rates) (a : ℕ) : Rules :=
  let q := Raised.TopService.localRules r a ⟨0,0⟩
  { q with prices := ⟨Available.simpleWork a r (Ticket.quarticWork r a),
      Available.simpleCalls r (Ticket.quarticCalls r a), q.prices.bits⟩ }

private theorem supports (r : Rates) (a : ℕ) (j : Internal d) :
    Matching.Support (makeRules r a) r Available.extent j ∧
    Matching.Support (makeRules r a) r (Matching.extent a) j := by
  obtain ⟨h, g⟩ := Raised.TopService.support r a ⟨0,0⟩ j
  exact ⟨⟨h.bits, h.degree⟩, ⟨g.bits, g.degree⟩⟩

noncomputable def rules (r : Rates) := makeRules r (max 17408 ((2 * GI.CFSG.rootExponent)^2))

theorem support (r : Rates) (j : Internal d) :
    Matching.Support (rules r) r Available.extent j ∧
    Matching.Support (rules r) r (Matching.extent (max 17408 ((2 * GI.CFSG.rootExponent)^2))) j :=
  supports r (max 17408 ((2 * GI.CFSG.rootExponent)^2)) j

variable (he : F.Exact) (T : Tables.Reduction r d) (hT : T.Correct) (hp : T.Priced)
    (main : GI.CFSG.Factors)

noncomputable def equations :
    EquationTop F hd k (rules r) (rules r).prices.work (rules r).prices.calls :=
  let H := (support r j).1
  let U := (support r j).2
  ofPrincipal he H T main.aut (Ticket.quartic he H U T main) hT hp
    (Ticket.quartic_correct he H U T main hT hp) (Ticket.quartic_priced he H U T main hp)

theorem confined (x : Call F hd k) (t : Ticket.Top x) :
    Raised.TopService.Confined ((equations he T hT hp main).run x t) :=
  let H := (support r j).1
  let U := (support r j).2
  confined_affine he H T main.aut (Ticket.quartic he H U T main)
    (Ticket.quartic_confined he H U T main) x t

end GI.Faithful.Ordinary.Frame.Quartic.Top
