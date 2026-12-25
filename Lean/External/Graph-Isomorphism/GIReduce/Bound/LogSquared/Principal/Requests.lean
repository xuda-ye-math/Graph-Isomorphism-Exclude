module

public import GIReduce.Bound.LogSquared.Principal.Table
public import GIReduce.Abelian.Types.Ordinary.Question

@[expose] public section

/-!
# Individual principal requests on raw affine inputs
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Principal
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

variable (ht : F.Exact) (hs : Mixed.Source y.frame F)
open GI.FiniteAlgebra.Transport
abbrev Question :=
  LinearSolver.QuestionOver (q.task.Label F) (fun a => GI.FiniteAlgebra.Solvable.part a)
    (Tables.Answer (q.task.Γ F))
    (q.task.PrincipalRequest F q.inside ha)
    (q.task.LinearFits F q.inside ha)

namespace Question

variable {q : Affine.Raw.Item F hd} {ha : ¬ q.task.topOnly F}

def mark : Question q ha → q.task.Mark F q.inside ha
  | .compare a s t => (.compare a s t,none)
  | .probe a => (.probe a,none)
  | .preliminary z y _ => (.preliminary y,z)

def state : Question q ha → Mixed.State
  | .compare a _ _ => q.task.compareState F q.inside ha a
  | .probe a => q.task.probeState F q.inside ha a
  | .preliminary _ _ _ => q.task.preliminaryState F q.inside ha

variable (w : Question q ha)

abbrev Reply := q.task.MarkReply F q.inside ha w.mark

abbrev Good := q.task.markGood F q.inside ha w.mark

def price := q.task.markMass F q.inside ha w.mark

theorem mass : w.state.mass = w.price := by
  cases w with
  | compare a => exact q.task.compare_mass F q.inside ha a
  | probe a => exact q.task.probe_mass F q.inside ha a
  | preliminary => exact q.task.preliminary_mass F q.inside ha

theorem positive : (1:ℝ) ≤ w.price := by
  have h : 0 < w.price := by
    cases w with
    | compare | probe => exact q.task.vector_pos F
    | preliminary => exact q.task.principal_pos F
  exact_mod_cast h

theorem edge {v : Internal d} {P : Frame v} (h : q.task.LinearEdges F q.inside ha a P) :
    Mixed.Edge d a (Mixed.ordinary P) w.state := by
  cases w with
  | compare z => exact h.compare z
  | probe z => exact h.probe z
  | preliminary => exact h.preliminary

end Question


end GI.LogSquared.Wide.Principal
end
