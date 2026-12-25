module

public import GIReduce.Bound.LogSquared.Active.Exact

@[expose] public section

/-!
# All ordered comparisons on the actual orbit sums
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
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

open GI.FiniteAlgebra.Transport
variable (z : q.task.leaf.job.Seed)

structure Cells (R : Frame j) (c : Rules) (w u work calls : ℕ) where
  run : q.task.OrbitRows F z → q.task.OrbitRows F z →
    Dialogue R c w u q.task.leaf.frame.Clipped
  valid : ∀ i j f, Checks f (run i j) →
    answers ((run i j).run f).data = (z.orbitSystem (q.task.gamma F)).table
      q.task.leaf.job.target i j
  priced : ∀ i j f, (run i j).localCost f ≤ work ∧ ((run i j).requests f).length ≤ calls

abbrev Matrix := q.task.OrbitRows F z × q.task.OrbitRows F z → q.task.leaf.frame.Clipped

def raw (v : Matrix q z) : q.task.OrbitGrid F z := fun i j => (v (i,j)).data

def area := (z.orbitPairs (q.task.gamma F)).length

variable (B : Cells q z R c w u work calls) (f : Inputs R c w u)

def batch : Dialogue R c w u (Matrix q z) :=
  Tables.Collect.fill q.task.leaf.frame.reject (fun a => B.run a.1 a.2)
    (z.orbitPairs (q.task.gamma F))

theorem batch_exact (hf : Checks f (batch q z B)) :
    (q.task.orbitRows F z).Exact (raw q z ((batch q z B).run f)) := by
  intro i j
  rw [raw,batch,Tables.Collect.at_index _ _ _ _ (z.orbitPairs_mem _ i j)]
  apply B.valid
  intro v hv
  apply hf
  rw [batch,Tables.Collect.requests]
  exact List.mem_flatMap.mpr ⟨(i,j),z.orbitPairs_mem _ i j,hv⟩

theorem batch_price :
    (batch q z B).localCost f ≤ area q z * work ∧
    ((batch q z B).requests f).length ≤ area q z * calls := by
  rw [batch,Tables.Collect.localCost,Tables.Collect.requests]
  exact ⟨Query.map_sum_le _ _ _ (fun a _ => (B.priced a.1 a.2 f).1),
    Query.flatMap_length_le _ _ _ (fun a _ => (B.priced a.1 a.2 f).2)⟩


end GI.LogSquared.Wide.Active
end
