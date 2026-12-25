module

public import GIReduce.Abelian.Types.Ordinary.Equation
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Equation

@[expose] public section

/-!
# The three kinds of recursive principal addresses

Each address has an actual state in the mixed ledger. The record
keeps the typed local vectors, or the generator pair together with
the probe needed by the preliminary solver.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.LinearSolver

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary
open GI.Abelian.Preliminary GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k e : ℕ} {j u : Internal d} {hd : 5 ≤ d} {p : Monomial}
    {R : Ordinary.Frame j} {F : Ordinary.Frame u}
    {v : Internal d} {P : Ordinary.Frame v} {a b : ℕ}

inductive QuestionOver (I : Type) (V : I → Type) (B Y : Type) (fits : Y → Prop) where
  | compare (a : I) (s t : V a)
  | probe (a : I)
  | preliminary (b : B) (y : Y) (h : fits y)

abbrev Question (x : F.Equation hd k) :=
  QuestionOver (x.source.request.task.Label F) (fun a => GI.FiniteAlgebra.Solvable.part a)
    (Tables.Answer (x.source.request.task.Γ F))
    (x.source.request.task.PrincipalRequest F x.source.inside x.live)
    (x.source.request.task.LinearFits F x.source.inside x.live)

namespace Question

variable {x : F.Equation hd k}

def mark : Question x → x.source.request.task.Mark F x.source.inside x.live
  | .compare a s t => (.compare a s t,none)
  | .probe a => (.probe a,none)
  | .preliminary z y _ => (.preliminary y,z)

def state : Question x → Mixed.State
  | .compare a _ _ => x.source.request.task.compareState F x.source.inside x.live a
  | .probe a => x.source.request.task.probeState F x.source.inside x.live a
  | .preliminary _ _ _ => x.source.request.task.preliminaryState F x.source.inside x.live

variable (w : Question x)

abbrev Reply := x.source.request.task.MarkReply F x.source.inside x.live w.mark

abbrev Good := x.source.request.task.markGood F x.source.inside x.live w.mark

def price := x.source.request.task.markMass F x.source.inside x.live w.mark

theorem mass : w.state.mass = w.price := by
  cases w with
  | compare a => exact x.source.request.task.compare_mass F x.source.inside x.live a
  | probe a => exact x.source.request.task.probe_mass F x.source.inside x.live a
  | preliminary => exact x.source.request.task.preliminary_mass F x.source.inside x.live

theorem positive : (1:ℝ) ≤ w.price := by
  have h : 0 < w.price := by
    cases w with
    | compare | probe => exact x.source.request.task.vector_pos F
    | preliminary => exact x.source.request.task.principal_pos F
  exact_mod_cast h

theorem edge (h : x.source.request.task.LinearEdges F x.source.inside x.live a P) :
    Mixed.Edge d a (Mixed.ordinary P) w.state := by
  cases w with
  | compare z => exact h.compare z
  | probe z => exact h.probe z
  | preliminary => exact h.preliminary

end Question

end GI.Faithful.Ordinary.Elementary.LinearSolver
