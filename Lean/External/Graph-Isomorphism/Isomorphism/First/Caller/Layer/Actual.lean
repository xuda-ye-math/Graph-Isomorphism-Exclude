module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Caller.Layer.Program
public import Isomorphism.First.Caller.Layer.Chosen
public import Isomorphism.First.Caller.Parent.Prepare
public import Isomorphism.First.Caller.Orbit.Registered

@[expose] public section

/-!
# Registered hierarchy with the computed parent map

The pair-closure solver and quotient columns are fixed once. The
matrix action is the only supplied code inside the loop.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables

def setup := prepare First.Least.choice

def hierarchy (deg : ℕ) (stage : Block) :=
  First.Level.program deg (prep setup deg) stage

variable {deg k : ℕ} {r : Rates} {h : GI.CFSG.Factors}
    (B : Stage deg k (frameServices r h))

def ofStage : Orbits.Levels deg k (frameServices r h) :=
  levels setup B (fun _ hd => Fixed.Prefix.service_correct r hd h.aut)

theorem stage_code : (ofStage B).code = hierarchy deg B.code := rfl

theorem stage_price :
    (ofStage B).A = coefficient setup B ∧ (ofStage B).b = powerBound setup B :=
  ⟨rfl,rfl⟩

end GI.Graph.FirstPlans.Frame.Layers
