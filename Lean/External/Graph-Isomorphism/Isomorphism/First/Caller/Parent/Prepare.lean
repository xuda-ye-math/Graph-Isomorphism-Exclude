module

public import Isomorphism.First.Caller.Parent.Program
public import Isomorphism.First.Caller.Parent.Price

@[expose] public section

/-!
# One layer from the row-action selector alone

The program extracts the ordered row generators, runs the selector on
a copy, restores the legend and reconstructs every upper column before
the original unmodified packet.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables GI.RAM.First.Parent

def Choice.build (L : Choice) (P : Projection) (H : Parent) : Prepare where
  program k := .seq (L.select P k) (H.program k)
  A := L.totalA P H
  b := L.totalB P H
  run := by
    intro k G _ n d s R ρ c hn u hl hh
    let p := Least.layer ρ R.gens R.generated hn
    have ht := (L.select_run R ρ c P k hn u hl hh).seq (H.run k R p c u hl hh)
    apply ht.mono
    rw [source,List.length_append]
    exact L.price P H k _ _ _ (packet_size R c ρ) (legend_size p)

def prepare (L : Choice) : Prepare := L.build projection parent

theorem prepare_program (L : Choice) (k : ℕ) :
    (prepare L).program k = .seq (L.select projection k) (parent.program k) := rfl

theorem prepare_bound (L : Choice) :
    (prepare L).b = max (max projection.b L.b) (max 2 (2*parent.b)) := rfl

end GI.Graph.FirstPlans.Frame.Layers
