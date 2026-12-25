module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Sweep
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Lift

@[expose] public section

/-!
# A trial and its child packet

The chosen translation determines three constraints for every
entry of the child grid. The recursive result is kept unshifted
during the traversal. Translation is applied once, at the parent,
immediately before merging the ordered list of trial answers.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LowerOps (conditions)

namespace Stage

variable (x : Stage)

abbrev Parent := Fin x.m
abbrev Index := x.L.Index
abbrev Reply := Answer x.z.H
abbrev Work := x.z.place
abbrev Cmd := x.Work.Cmd
abbrev act := x.job.conj

local instance membership : DecidablePred (· ∈ x.bot) := x.A.membership x.z.S

local instance abelian_section : IsMulCommutative (ChiefStep.sectionGroup x.bot x.top) := x.abelian

theorem conj_ker : x.top ≤ x.act.toPerm.ker := x.L.kernel

variable (D : x.z.At x.U) (b : x.Parent) (u : x.z.H) (i : x.Index)

abbrev target := OrbitLayer.target x.L u i
def terms := conditions x.job b (x.target u i)
def inner (j k : x.Index) : x.Cmd := Labelled.Subsets.Scoped.impose x.Work (x.terms b u i j k)
def impose := matrix (x.inner b u i)
def table := (x.impose b u i).run x.z.f
def child : x.Cmd := D x.act x.conj_ker (x.table b u i)
def trial : x.Cmd :=
  x.layer.trial x.z.S x.Work.x.r x.z.t x.Work.hd x.L b x.c u (D x.act x.conj_ker) i

def fee := x.L.reps.length ^ 2 * OrbitLayer.prepareUnits x.n x.L.reps.length x.z.s *
  x.z.t.measure x.z.R ^ x.Work.x.r.operation

theorem trial_eq : x.trial D b u i = (Query.charge x.fee (x.impose b u i)).bind fun grid =>
    (D x.act x.conj_ker grid).bind fun z => .done (shift (x.target u i) z) := rfl

theorem small_table : SmallCells x.z.s (x.table b u i) :=
  matrix_compact _ _ (fun _ _ => x.z.S.impose_compact _ _ _ _ _)

def sub : Board where
  z := x.z
  n := x.L.reps.length
  τ := x.act
  c := x.table b u i
  small := x.small_table b u i

theorem trial_run : (x.trial D b u i).run x.z.f =
    shift (x.target u i) ((x.child D b u i).run x.z.f) := by
  rw [trial_eq]
  exact (Abelian.trial_formula x.z.f x.fee (x.impose b u i) (D x.act x.conj_ker)
    (shift (x.target u i))).1

theorem trial_log : x.Work.log (x.trial D b u i) =
    x.Work.log (x.impose b u i) ++ x.Work.log (x.child D b u i) := by
  rw [trial_eq]
  exact (Abelian.trial_formula x.z.f x.fee (x.impose b u i) (D x.act x.conj_ker)
    (shift (x.target u i))).2

end Stage

end GI.Quartic.TableRAM.Lifted.Cover


