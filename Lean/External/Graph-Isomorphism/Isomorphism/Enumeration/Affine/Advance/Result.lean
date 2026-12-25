module

public import Isomorphism.Quartic.Affine.Advance.Result
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Advance.Abelian
public import Isomorphism.Enumeration.Affine.Advance.Given
public import Isomorphism.Enumeration.Affine.Advance.Interface
public import Isomorphism.Enumeration.Affine.Seed.Flow

@[expose] public section

/-!
# Uniform RAM programs for both principal advances
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

theorem enumerationPerfectRoutine (i : ℕ) {a : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) :
    Descent.Routine (fun z : PerfectCase i => z.d) (fun z => z.enumerationCap)
      PerfectCase.argument (fun z => advanceCode z.u (z.step H)) := by
  intro α e k
  refine Seed.enumerationScaled (d := fun j => (e j).d) (N := fun j => (e j).N)
    i (fun j => (e j).argument) (fun j => advanceCode (e j).u ((e j).step H))
    (fun j => (e j).hd) (fun j => (e j).h.large) ?_
  intro Γ hx hd hw
  have h := PerfectCase.Given.enumerationRead (e := e) a hx hd hw
  apply cases_word h.small_bit
  · exact (h.reindex Subtype.val).regular H Subtype.property
  · exact (h.reindex Subtype.val).recognized H Subtype.property

theorem enumerationAdvances (i : ℕ) {a : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) : EnumerationAdvances i H :=
  ⟨enumerationAbelianRoutine i a,enumerationPerfectRoutine i H⟩

end GI.RAM.First.Quartic.Inflation.Affine.Principal
