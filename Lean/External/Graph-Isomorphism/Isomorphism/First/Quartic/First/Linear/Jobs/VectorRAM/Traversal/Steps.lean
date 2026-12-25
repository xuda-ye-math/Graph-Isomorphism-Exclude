module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Descent
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Traversal.Children

@[expose] public section

/-!
# Equations of the affine descent

We expose both components of the recursive computation, its result
and its complete ordered request log. In particular a rejected upper
call contributes exactly the upper log.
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

namespace Node

variable (b : Node a)

abbrev screen (hs : b.M.action.Simple) :=
  a.simple b.i b.x b.bounds b.positive hs b.silent

theorem simple {hs : PLift b.M.action.Simple} (sel : b.M.select b.positive = .inr hs) :
    b.log = a.log (b.screen hs.down).body ∧
    b.output = Solvable.reply b.act ((b.screen hs.down).body.run a.respond) := by
  unfold log output result process
  rw [Descent.Enumeration.build,sel]
  change a.log ((b.screen hs.down).body.bind fun r => .done (b.M.clip r)) = _ ∧
    Solvable.reply b.act
      ((((b.screen hs.down).body.bind fun r => .done (b.M.clip r)).run a.respond).data) = _
  rw [a.log_map,Query.run_bind]
  exact ⟨rfl,congrArg (Solvable.reply b.act)
    (GI.Vector.Affine.Frame.clip_eq _ (a.valid (b.screen hs.down)).2)⟩

end Node

namespace Fork

variable (t : Fork a)

abbrev Selected := t.b.M.select t.b.positive = .inl t.C

def after (y : t.C.upper.Clipped) : a.Dialog t.b.M.Clipped :=
  (Descent.Enumeration.follow t.b.i t.b.x t.C t.b.silent a.denominator.gens
    a.denominator.generated t.next y).body

theorem equation (sel : t.Selected) :
    t.b.log = t.upper.log ++ a.log (t.after t.upper.result) ∧
    t.b.result = (t.after t.upper.result).run a.respond := by
  unfold Node.log Node.result Node.process
  rw [Descent.Enumeration.build,sel]
  change a.log (t.upper.process.body.bind t.after) = _ ∧
    (t.upper.process.body.bind t.after).run a.respond = _
  exact ⟨a.log_bind _ _,Query.run_bind ..⟩

theorem reject (h : t.upper.result.data = none) :
    t.after t.upper.result = .done t.b.M.reject := by
  unfold after Descent.Enumeration.follow
  split
  · rfl
  next z e => cases h.symm.trans e

theorem failed (sel : t.Selected) (h : t.upper.result.data = none) :
    t.b.log = t.upper.log ∧ t.b.output = [false] := by
  obtain ⟨l,r⟩ := t.equation sel
  rw [t.reject h] at l r
  unfold Node.output
  rw [r]
  exact ⟨l.trans (List.append_nil _),rfl⟩

namespace Hit

variable {t : Fork a} (h : t.Hit)

theorem accept : t.after t.upper.result =
    h.lower.process.body.bind fun v => .done (GI.Vector.Affine.Job.liftClipped t.C h.z v) := by
  unfold after Descent.Enumeration.follow
  split
  next e => cases e.symm.trans h.hit
  next z e =>
    obtain rfl := Option.some.inj (h.hit.symm.trans e)
    erw [dite_eq_left h.valid,dite_eq_left h.permits]
    rfl

abbrev shifted := Dispatch.Result.shift (listGroup h.z.generators).subtype h.z.rep
  h.lower.result.data

theorem success (sel : t.Selected) :
    t.b.log = t.upper.log ++ h.lower.log ∧ t.b.output = Solvable.reply t.b.act h.shifted := by
  obtain ⟨l,r⟩ := t.equation sel
  erw [h.accept,a.log_map] at l
  erw [h.accept,Query.run_bind] at r
  unfold Node.output
  rw [r]
  exact ⟨l,rfl⟩

end Hit
end Fork

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Traversal

