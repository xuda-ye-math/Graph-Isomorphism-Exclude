module

public import Isomorphism.Quartic.Affine.Advance.Result
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Advance.Abelian
public import Isomorphism.SingleExponential.Affine.Advance.Given
public import Isomorphism.SingleExponential.Affine.Advance.Interface
public import Isomorphism.SingleExponential.Affine.Seed.Flow

@[expose] public section

/-!
# Uniform RAM programs for both principal advances
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

theorem singleExponentialPerfectRoutine (i : ℕ) {a : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) :
    Descent.Routine (fun z : PerfectCase i => z.d) (fun z => z.singleExponentialCap)
      PerfectCase.argument (fun z => advanceCode z.u (z.step H)) := by
  intro α e k
  refine Seed.singleExponentialScaled (d := fun j => (e j).d) (N := fun j => (e j).N)
    i (fun j => (e j).argument) (fun j => advanceCode (e j).u ((e j).step H))
    (fun j => (e j).hd) (fun j => (e j).h.large) ?_
  intro Γ hx hd hw
  have h := PerfectCase.Given.singleExponentialRead (e := e) a hx hd hw
  apply cases_word h.small_bit
  · exact (h.reindex Subtype.val).regular H Subtype.property
  · exact (h.reindex Subtype.val).recognized H Subtype.property

theorem singleExponentialAdvances (i : ℕ) {a : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) : SingleExponentialAdvances i H :=
  ⟨singleExponentialAbelianRoutine i a,singleExponentialPerfectRoutine i H⟩

end GI.RAM.First.Quartic.Inflation.Affine.Principal
