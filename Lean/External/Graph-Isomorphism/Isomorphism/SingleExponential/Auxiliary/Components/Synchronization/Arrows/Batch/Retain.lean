module

public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.Direct
public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Handle

@[expose] public section

/-!
# Same-degree ordinary comparisons on the parent's forest

The subgroup in each request acts on the original ordered letters.
Each comparison starts with exactly its transmitted list and the identity
translate. Its target already incorporates the offset of the branch.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Direct

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open Adaptive First.Quartic.Inflation.Affine.Mixed

variable {c : ℕ} {w : Site} (a : Part w) (s : Direct a.q w.j.dimension c)

variable (j : Fin s.n)

def frame : Frame history (s.job j).charged :=
  Frame.retain (q := a.base) (s.N j) (s.job j).charged.T (s.job j).charged.ht
    _ (s.job j).charged.hM a.frame le_top (s.job j).listed (s.job j).top

theorem inherited : w.x.size.Inherited (s.frame a j).size := by
  have h := Frame.inherited (q := a.base) (s.N j) (s.job j).charged.T (s.job j).charged.ht
    _ (s.job j).charged.hM a.frame le_top (s.job j).listed (s.job j).top
  have e := a.inherited
  exact ⟨h.same.trans e.same, h.sub.trans e.sub, h.cut.trans e.cut⟩

theorem listed : (s.frame a j).l = (s.job j).listed := entries.initial_list (s.job j)

theorem exact : (s.frame a j).solutions = s.S j :=
  (Frame.retained_solutions (q := a.base) (s.N j) (s.job j).charged.T (s.job j).charged.ht
    _ (s.job j).charged.hM a.frame le_top (s.job j).listed (s.job j).top).trans (s.request j).exact

def issue : w.parent.Child c (.same s.t s.ht) := by
  refine ⟨entries.ordinary (s.job j) (s.frame a j),s.inherited a j,?_⟩
  change s.t * (8 * (s.job j).dimension) ^ 16 ≤ (8 * w.j.dimension) ^ 16
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Delay.fits s.ht (s.small j)).le _)).trans
    (Delay.saving s.ht (s.job j).read.hM (s.small j))

theorem cost : entries.space (s.issue a j).val.p ≤ w.j.env := by
  change (s.request j).job.env ≤ _
  rw [Request.env]
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

def unpack (r : ∀ j, (s.issue a j).val.Answer) : s.Replies :=
  fun k => ⟨(r k).answer, (r k).exact.trans (s.exact a k), (r k).short⟩

variable (finish : s.Replies → Nonfull a.q.goal)

def back (r : s.Replies) : w.x.Restriction :=
  returnTo w.x ((finish r).weaken a.keeps)

def batch : Batch w.parent c where
  k := .same s.t s.ht
  n := s.n
  count := s.count
  issue := s.issue a
  back r := s.back a finish (s.unpack a r)

def task : w.Task c :=
  ⟨(s.batch a finish).instruction entries.normal,fun f {_} hj =>
    (s.batch a finish).preserves (entries.contract f) entries.space (s.cost a) hj⟩

def returned (f : entries.Steps c) : s.Replies :=
  s.unpack a (fun j => (entries.contract f).probeAnswer w.parent (s.issue a j))

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Direct
