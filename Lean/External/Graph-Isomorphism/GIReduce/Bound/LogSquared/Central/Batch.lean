module

public import GIReduce.Bound.LogSquared.Central.SurveyCost
public import GIReduce.Bound.LogSquared.Central.Refine

@[expose] public section

/-!
# The remaining nonzero homogeneous questions

Zero vectors are handled before any homogeneous request. The list
of actual requests includes repetitions and its length is bounded
by the square of the original dimension.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

namespace Survey
open GI.LogSquaredBudget (sum product power)
variable {s b : ℕ} [DecidableEq P]

structure Service (d k r a b : ℕ) where
  ask {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (F : Frame.{0,0} p P d) (h : F.Envelope k s) (u : Chief.FromCover F s)
    (T : F.Chief) (A : Pack F.initial Chief.tablePower r) (x : F.VectorPair) :
    {z : F.Raw × ℕ // x.Good z.1 ∧ z.2 ≤ LogSquaredBudget a b s d}

variable (D : Service d k r a b) (t : Ledger N r N.dimension)
    (h : N.Envelope k s) (u : Chief.FromCover N s) (v w : N.V)

abbrev last := t.tally.result.val.last

def reply (x : (last t).child.VectorPair) :=
  D.ask _ (envelope (last t) h) (source (last t) u) t.series
    ⟨t.tally.result.val.packed,t.tally.result.property⟩ x

def raw (x : (last t).child.VectorPair) := (reply D t h u x).val.1

def table := ((last t).batch v w).run (raw D t h u)

theorem good : (last t).GoodGrid v w (table D t h u v w) :=
  (last t).batch_exact v w _ fun x _ => (reply D t h u x).property.1

def work := ((((last t).batch v w).requests (raw D t h u)).map
  fun x => (reply D t h u x).val.2).sum

theorem work_bound : work D t h u v w ≤
    LogSquaredBudget (1*k*2+a) (2*k*2+b) s d := by
  have hb : N.Bounds s := ⟨h.large,h.characteristic,h.degree,h.width,h.points,h.gens⟩
  have ht := ((last t).batch_bound v w (raw D t h u) hb).2.1
  have hz := Query.map_sum_le (((last t).batch v w).requests (raw D t h u))
    (fun x => (reply D t h u x).val.2) (LogSquaredBudget a b s d)
    (fun x _ => (reply D t h u x).property.2)
  exact hz.trans (product (ht.trans (power (dimension h) 2)) (le_refl _))

end Survey
end GI.LogSquared.Central
