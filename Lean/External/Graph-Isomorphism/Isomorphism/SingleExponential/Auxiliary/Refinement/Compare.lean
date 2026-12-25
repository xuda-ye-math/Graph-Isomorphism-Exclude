module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Interpret

@[expose] public section

/-!
# Testing the semisimple comparison

A full answer proves the whole layer. A failed individual test
selects its ordinary movement. Only joint failure after individual
success is sent to the component procedure.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Refinement

namespace Reduction

open RefinementRAM

namespace Arena

variable {w : Site} {t : w.Prepared} {r : t.Ready} {P : Prop} {c : ℕ}
    (a : Arena t r P) (s : a.States)
variable (d : Displayed w.x) (S : SmallTable.Solver) (hc : 2 ≤ c) (E : Engine c)
    (e : IsSemisimpleRing s.P.coeff) (b : IsSemisimpleRing s.R.coeff)

open scoped Classical in
def compare : a.Step s c :=
  if ok : (a.part s e b).q.goal = Set.univ then .finish (.pass (a.full s e b ok))
  else if v : (a.part s e b).q.individual then
    a.interpret s e b (E w d (a.part s e b) a.strict (a.rightSize s) (a.leftSize s) ok v)
  else .finish (.stop (.inl (mismatch (a.part s e b) d a.strict S hc v)))

theorem yes (ok : (a.part s e b).q.goal = Set.univ) :
    a.compare s d S hc E e b = .finish (.pass (a.full s e b ok)) := by
  unfold compare
  exact dite_eq_left ok

theorem further (ne : (a.part s e b).q.goal ≠ Set.univ) (v : (a.part s e b).q.individual) :
    a.compare s d S hc E e b =
    a.interpret s e b (E w d (a.part s e b) a.strict (a.rightSize s) (a.leftSize s) ne v) := by
  unfold compare
  exact (dite_eq_right ne).trans (dite_eq_left v)

theorem failed (ne : (a.part s e b).q.goal ≠ Set.univ) (v : ¬ (a.part s e b).q.individual) :
    a.compare s d S hc E e b =
    .finish (.stop (.inl (mismatch (a.part s e b) d a.strict S hc v))) := by
  unfold compare
  exact (dite_eq_right ne).trans (dite_eq_right v)

end Arena
end Reduction

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
