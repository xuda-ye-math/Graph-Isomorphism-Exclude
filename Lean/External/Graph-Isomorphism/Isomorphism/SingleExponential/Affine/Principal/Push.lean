module

public import Isomorphism.Quartic.Affine.Principal.Push
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Advance.Interface

@[expose] public section

/-!
# Saving the stack across an advancing layer
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear

namespace Collect

open GI.Vector.Affine.Frame Control

variable {i a : ℕ} {H : ∀ d, GI.Simple.ExceptionalAut.{0} d a}

theorem push_flow_singleExponential {α : Type} {k : ℕ} (z : α → Leaf i) (s y : α → Bits)
    {K : ∀ j, (z j).M.NormalNode}
    (A : ∀ j, (z j).M.Advance (K j) a ((z j).d+2+Nat.clog 2 (z j).N))
    (run : Flow (k+1) (fun j => (z j).d) (fun j => (z j).singleExponentialCap) y
      (fun j => advanceCode (z j).u (A j))) :
    Flow k (fun j => (z j).d) (fun j => (z j).singleExponentialCap)
      (fun j => enter (s j) (z j).input (y j)) (fun j => pushed (z j) (s j) (A j)) := by
  refine (run.framed (fun j => Driver.frame (s j) ++ (z j).input)).seq (Flow.word ?_)
  have hw := Restrict.input (fun j =>
    Driver.frame (Driver.frame (s j) ++ (z j).input) ++ advanceCode (z j).u (A j))
  obtain ⟨ht,ha⟩ := Fields.split hw
  obtain ⟨hs,hx⟩ := Fields.split ht
  unfold advanceCode at ha
  exact push_word hs hx (Fields.split ha).1 ha

def singleExponentialAbelianRule (i a : ℕ) : Relation :=
  Control.row (fun z : AbelianCase i × Bits => z.1.d) (fun z => z.1.singleExponentialCap)
    (fun z => enter z.2 z.1.toLeaf.input z.1.argument)
    (fun z => pushed z.1.toLeaf z.2 (z.1.step a))

def singleExponentialPerfectRule (i : ℕ) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) : Relation :=
  Control.row (fun z : PerfectCase i × Bits => z.1.d) (fun z => z.1.singleExponentialCap)
    (fun z => enter z.2 z.1.toLeaf.input z.1.argument)
    (fun z => pushed z.1.toLeaf z.2 (z.1.step H))

theorem run_abelian_singleExponential (adv : SingleExponentialAdvances i H) : Runs (singleExponentialAbelianRule i a) := by
  apply from_routine
  intro α f k
  exact push_flow_singleExponential (fun j => (f j).1.toLeaf) (fun j => (f j).2)
    (fun j => (f j).1.argument) (fun j => (f j).1.step a)
    (adv.abelian (fun j => (f j).1) (k+1))

theorem run_perfect_singleExponential (adv : SingleExponentialAdvances i H) : Runs (singleExponentialPerfectRule i H) := by
  apply from_routine
  intro α f k
  exact push_flow_singleExponential (fun j => (f j).1.toLeaf) (fun j => (f j).2)
    (fun j => (f j).1.argument) (fun j => (f j).1.step H)
    (adv.perfect (fun j => (f j).1) (k+1))

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
