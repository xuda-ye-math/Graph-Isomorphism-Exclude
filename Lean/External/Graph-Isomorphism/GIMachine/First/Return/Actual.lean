module

public import GIMachine.First.Return.Caller
public import GIMachine.First.Lift.Solver

@[expose] public section

/-!
# A concrete postprocessor for the first table

The typed computation constructs a single stabilizer chain on the
disjoint union of the two domains and reuses it for every requested
first-coordinate permutation. The bit program includes both adapters.
-/

noncomputable section

namespace GI.RAM.First.Return

open GI.Graph

def finalProgram (slot k : ℕ) := caller Lift.solver slot k

def coefficient (k : ℕ) := A Lift.solver k

def power := E Lift.solver

theorem power_eq : power = 1680 := rfl

theorem coefficient_positive (k : ℕ) : 0 < coefficient k :=
  fee_positive _ _

theorem final_run (slot k : ℕ) (hs : slot < k)
    (w : Payload) (xs : w.Items) (hf : w.FaithfulFirst)
    (hy : ∀ y ∈ xs, y ∈ listGroup w.body.1) (hlen : xs.length ≤ w.p^2)
    (s : State)
    (hw : s.reg slot = w.headerColumns ++ (Codec.permutation w.p).list.put (xs.map Prod.fst))
    (he : ∀ i, k ≤ i → s.reg i = []) :
    RunsTo (finalProgram slot k) s (s.set slot (w.output xs))
      (coefficient k * (w.encode.length+2)^power) :=
  caller_run Lift.solver slot k hs w xs hf hy hlen s hw he

end GI.RAM.First.Return
