module

public import Isomorphism.First.Quartic.Terminal.Trial

@[expose] public section

/-!
# Filling a complete cache row

Numeric mask order agrees with the order of the mathematical traversal.
This preserves the sequence of queries even for masks with equal output.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Round

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic.Terminal GI.RAM.Formula
open GI.Tables GI.Tables.Label.Frontier

variable (J : Round)

def solveAt := Label.Frontier.entry J.T.D.S J.T.D.B.r J.T.D.B.t J.T.D.B.hd J.T.c J.z J.x

def task := Collect.fill none J.solveAt (masks J.T.m)

def output := J.T.memo (J.task.run J.T.D.B.f)

def log := J.task.requests J.T.D.B.f

def value (j : Fin (2^J.T.m)) := J.T.D.wire ((J.solveAt (mask j)).run J.T.D.B.f)

def cost (j : Fin (2^J.T.m)) := (J.solveAt (mask j)).requests J.T.D.B.f

theorem output_eq :
    J.output = Codec.nat.put (2^J.T.m) ++ (List.finRange (2^J.T.m)).flatMap J.value := by
  rw [output,Board.memo,vector_eq]
  have h : J.task.run J.T.D.B.f = (fun Y => (J.solveAt Y).run J.T.D.B.f) :=
    funext fun Y => Collect.at_index none J.solveAt _ _ (present Y)
  rw [h]
  rfl

theorem log_eq : J.log = (List.finRange (2^J.T.m)).flatMap J.cost := by
  rw [log,task,Collect.requests,← masks_order,List.flatMap_map]
  rfl

theorem run : Run (fun J : Round => J.T.D.B) input output log := by
  have each := Cell.run.pull (fun a : Σ J : Round, Fin (2^J.T.m) => ⟨a.1,mask a.2⟩)
  have h : Transform input (fun J => Codec.nat.put (2^J.T.m)) :=
    fun e hw => (readRound (J := e) hw).count.put
  refine (Run.array (B := fun J : Round => J.T.D.B)
    (fun J => 2^J.T.m) input value cost h ?_).congr (fun _ => rfl)
    (fun J => J.output_eq.symm) (fun J => J.log_eq.symm)
  exact each.congr (fun _ => by rw [Cell.input,mask_rank]) (fun _ => rfl) (fun _ => rfl)

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Round
