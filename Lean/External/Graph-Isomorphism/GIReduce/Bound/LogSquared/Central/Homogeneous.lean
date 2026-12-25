module

public import GIReduce.Bound.LogSquared.Central.Batch
public import GIReduce.Bound.LogSquared.Affine.Simple

@[expose] public section

/-!
# From ordinary vector transport to exact homogeneous transport

The service sees only nonzero vectors on a common child equipped with
a chief series and a compact permutation action. An independent scalar
phase repairs the information lost by projecting the exact answers.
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
variable (main : CFSG) (D : Service d k r a b) (B : Cyclic.Block)

def costA (k c a : ℕ) := setupA k + (1*k*2+a) + Clamp.refineA k c
def costB (k c b : ℕ) := setupB k + (2*k*2+b) + 1 + Clamp.refineB k c + 1

def ordinary : Affine.Ordinary d k where
  run F h u hn hs v w :=
    let t := run main r F hs hn
    let z := Clamp.refineGrid t.tally.result v w (table D t h u v w) (good D t h u v w) B hs
    ⟨z.answer,z.exact,setup t + work D t h u v w + z.charge⟩

theorem ordinary_rate :
    Affine.Rate (ordinary main D B) (costA k B.fee a) (costB k B.fee b) := by
  intro p s hp P fp dp F h u hn hs v w
  let t := run main r F hs hn
  have hz := Clamp.grid_bound t.tally.result v w (table D t h u v w) (good D t h u v w) B hs h
  exact sum (sum (setup_cost t h) (work_bound D t h u v w)) hz

end Survey
end GI.LogSquared.Central
