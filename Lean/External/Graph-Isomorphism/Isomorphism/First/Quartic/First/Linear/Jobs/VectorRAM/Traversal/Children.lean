module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Descent
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Traversal.Root

@[expose] public section

/-!
# Children on a correct dialogue

An upper hit has already certified the denominator inclusions required
by the semantic continuation. The executable continuation can use its
generators immediately. A failed upper call never creates a lower job.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound

variable {α β : Type} {Γ : Formula.Context α}

open GI.Faithful GI.RAM.First.Quartic.Inflation

variable {a : Root}

structure Fork (a : Root) where
  b : Node a
  C : b.M.Cut

namespace Fork

variable (t : Fork a)

def upper : Node a where
  M := t.C.upper
  i := t.b.i.upper t.C
  same := t.b.same
  x := t.b.x.quotient t.C
  bounds := t.b.bounds.upper t.C
  sourced := t.b.sourced.upper t.C
  positive := t.C.upper_pos
  silent := t.b.i.upper_silent t.b.x t.b.silent t.C

abbrev rows := Affine.rows t.b.M.coords t.C.rows
abbrev keep := Labels.pair t.b.input t.rows

structure Hit (t : Fork a) where
  z : GeneratorCoset t.b.M.G
  hit : t.upper.result.data = some z

def next : Descent.Enumeration.Next t.b.i t.b.x t.C a.n a.r a.w a.c :=
  fun z hz ht hv =>
    Descent.Enumeration.build a.hd a.denominator a.simple (t.b.i.lower t.C z.generators ht)
      (t.b.x.checkedResidual t.C z hv) (t.b.bounds.lower t.C z.generators hz)
      t.C.lower_pos (t.b.i.lower_silent t.b.x t.b.silent t.C z ht hv)

namespace Hit

variable {t : Fork a} (h : t.Hit)

theorem correct : h.z.solutions = (t.b.x.quotient t.C).solutions := by
  have e := t.upper.exact_result
  rw [GI.Vector.Affine.Job.Exact,h.hit] at e
  exact e

theorem valid : (t.b.x.quotient t.C).Valid h.z :=
  ((t.b.x.quotient t.C).valid_iff _).mpr h.correct.le

theorem full : a.q.A.denote.ker ≤ (listGroup h.z.generators).map t.b.i.into :=
  (t.b.i.upper t.C).contains _ t.upper.silent h.z h.correct

theorem permits : t.b.i.permits a.denominator.gens h.z.generators :=
  (t.b.i.permits_iff a.denominator.gens a.denominator.generated _).mpr h.full

theorem short : h.z.generators.length ≤ Nat.card a.q.P * Nat.card a.q.P :=
  t.upper.result.short h.z h.hit

def lower : Node a where
  M := t.C.lower.restrict h.z.generators
  i := t.b.i.lower t.C h.z.generators h.full
  same := t.b.same
  x := t.b.x.checkedResidual t.C h.z h.valid
  bounds := t.b.bounds.lower t.C h.z.generators h.short
  sourced := t.b.sourced.lower t.C h.z.generators
  positive := t.C.lower_pos
  silent := t.b.i.lower_silent t.b.x t.b.silent t.C h.z h.full h.valid

abbrev carry := Codec.nat.put a.q.n ++ (Codec.permutation a.q.n).put (t.b.act h.z.rep)

end Hit
end Fork

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Traversal
