module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Trace
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Ambient

@[expose] public section

/-!
# Executing the prescribed restriction scheme

The only remaining subroutine is the terminal point comparison.
The outer direct case computes the ambient start and the policy
bytes internally. The trace is guarded using its actual request log.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

namespace Root

variable {α : Type} {Γ : Context α} {p : α → Problem}

theorem reserve_num (k : Access Γ p) :
    Num Γ (fun i => reserve (p i)) :=
  (((((Num.const _ 2).add k.size).add k.n).add k.cap).add (k.k.mul k.cap)).add
    (Plan.Initial.serialize k.toKnown).length

theorem begin_word (k : Access Γ p) :
    Word Γ (fun i => start (input (p i))) :=
  (Word.const _ [false,false]).append (writePair k.size.put
    (writePair (Plan.Initial.serialize k.toKnown) k.rectangle))

theorem width_num {n : α → ℕ} (h : Num Γ n) :
    Num Γ (fun i => LabelStack.width (n i)) := by
  have batch (b : ℕ) := (Cap.fixed_power h 2).mul
    (((Num.const Γ 2).mul (Cap.fixed_power h b)).add (Num.const Γ 1))
  have shared := (((Num.const Γ 15).mul h).add (Num.const Γ 9)).add (Cap.fixed_power h 15)
  exact ((Num.const Γ 4).mul ((shared.add (batch 15)).add (batch 7))).add (Num.const Γ 10)

theorem runs (terminal : Leaf.Solver) (k : Access Γ p) (port : Live Γ p) :
    Runs Γ p := by
  have n := reserve_num k
  have eff := Ready.effective (E := steps) (ready terminal) k port
  exact eff.plays (fun i => Stack.guarded (trace (p i)) (p i).active (fun _ h => h))
    (begin_word k) (width_num n) (Cap.fixed_power n 41) (Cap.fixed_power n 7)
    (fun i => bound (p i))

end Root

theorem solver (terminal : Leaf.Solver) : Solver := by
  intro α Γ p k port
  exact Root.runs terminal k port

theorem direct_of_leaf {r : Rates} {a : ℕ} (terminal : Leaf.Solver) : DirectRuns r a := by
  apply direct
  exact @solver terminal

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

