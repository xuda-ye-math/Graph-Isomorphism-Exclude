module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Actual

@[expose] public section

/-!
# Executing the projected intersection on a computed layer

The only callbacks besides short requests are the two tagged
ordinary restorations. The mass and frame estimates apply for
every possible sequence of callbacks.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

variable {r : Tables.Rates} {c : Rules}
    (T : Tables.Reduction r d) (U : Board a r c j) (hi : s.Fits w c)
    (resolve : ∀ q : s.Ticket w, Query (fun y : F.Request c => y.val.Reply) q.Reply)
    (f : ∀ y : F.Request c, y.val.Reply)

def feePower (a e : ℕ) := Perfect.raise (inputPower a).asWork (32 + e)

def fee (j : Internal d) (a e : ℕ) := (feePower a e).eval (Scales.mk d).F j.measure

noncomputable def reduce : Query (fun y : F.Request c => y.val.Reply) (Answer ((s.source w).D × (s.source w).D)) :=
  (s.left w).solve (s.right w) (s.offsetAction w) T (s.usable w ord U hi)
    (fee j a r.operation) resolve

noncomputable def children : List (s.Ticket w) :=
  (s.left w).visits (s.right w) (s.offsetAction w) T (s.usable w ord U hi)
    (fee j a r.operation) resolve f

theorem reduce_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (s.reduce w ord T U hi resolve).requests f, y.val.Good (f y))
    (hr : ∀ q ∈ s.children w ord T U hi resolve f,
      (∀ y ∈ (resolve q).requests f, y.val.Good (f y)) → q.job.Good ((resolve q).run f)) :
    values ((s.reduce w ord T U hi resolve).run f) = (s.left w).target (s.right w)
      (s.offsetAction w) :=
  (s.left w).solve_exact (s.right w) _ _ _ _ _ _ ht hp hf hr

theorem reduce_short :
    Tables.Compact (j.degree+j.degree) ((s.reduce w ord T U hi resolve).run f) :=
  (s.left w).solve_short (s.right w) _ _ _ _ _ _

theorem children_length : (s.children w ord T U hi resolve f).length ≤ 2 :=
  (s.left w).visit_limit (s.right w) _ _ _ _ _ _

theorem children_mass (models : GI.CFSG.Factors) :
    ((s.children w ord T U hi resolve f).map (fun q => q.frame.taskMass)).sum ≤
      2 * (20480 * F.activeMass b) :=
  (s.source w).trace_mass b (s.contains w)
    (fun i => (s.source w).classified_size models b i (s.contains w)) _
    (s.children_length w ord T U hi resolve f)

theorem child_controls (q : s.Ticket w) :
    q.frame.topLog ≤ F.topLog ∧ q.frame.maxLog ≤ F.maxLog :=
  (s.source w).ticket_controls b q

theorem child_step {s : F.Stage false}
    (q : s.Ticket w) (models : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (h : 0 < q.frame.taskMass) :
    Tasks.Label.Step q.frame.taskLabel F.taskLabel :=
  (s.source w).first_ticket models estimates (s.contains w) (s.left_aligned w)
    (s.right_aligned w) q h

end GI.Faithful.Ordinary.Frame.Stage
