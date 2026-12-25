module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Nonprincipal.Accounting
public import GIReduce.Bound.Height.Equations.Potential

@[expose] public section

/-!
# A preliminary child below the actual ordinary parent

Measure the denoted affine images before restricting the successful
top. The selected supporting slot supplies a unit potential drop,
also when the equation is reached on a two-copy side.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Abelian.Preliminary

include hn ha in
theorem orbit_charges {c : ℕ} (bound : Simple.OuterOrder.{0} c) (hc : c ≤ GI.CFSG.Scale.window) :
    ((∀ O, ¬ success (q.OrbitFamily F w O)) ∧ Cheap (q.OrbitFamily F w) (q.orbitWeight F w)) ∨
    ∃ E : ∀ O, Subgroup (q.OrbitFamily F w O), ∃ _ : ∀ O, (E O).Characteristic,
      (∀ O, GI.Abelian.Heavy.Accept (E O)) ∧ Charges (q.orbitWeight F w) E :=
  direct_charges bound hc (q.orbit_admissible F w hn ha) (q.orbit_uniform F w hn)

end GI.Faithful.Ordinary.Elementary.Task

namespace GI.Faithful.Ordinary.Frame.Equation

open GI.Faithful.Ordinary.Elementary GI.Abelian.Types GI.Height GI.Abelian.Preliminary
open GI.Vector.Affine GI.Tasks
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}

attribute [local instance] Task.finiteImage

private theorem transfer_price {K L : Type} [Group K] [Group L] [Finite K] [Finite L]
    {b : ℝ} (he : Nonempty (K ≃* L)) (ht : 1 < Nat.card K)
    (hp : Nontrivial L → potential L + 1 ≤ b) :
    potential K + 1 ≤ b := by
  obtain ⟨e⟩ := he
  rw [potential.congr e]
  exact hp (Finite.one_lt_card_iff_nontrivial.mp (ht.trans_eq (Nat.card_congr e.toEquiv)))

private theorem step_of_peak {I : Type} [Fintype I] {K : I → Type}
    [∀ i, Group (K i)] [∀ i, Finite (K i)] (hp : peak K + 1 ≤ F.taskPotential) :
    Label.Step (label K) F.taskLabel :=
  ⟨peak_nonneg _,(add_le_add le_rfl (by norm_num : (1:ℝ)/2^15 ≤ 1)).trans hp⟩

variable (x : F.Equation hd k) (hx : x.Inside)
    (models : GI.CFSG.Factors) (outer : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (w : x.source.request.task.leaf.job.Seed)
    (hn : ¬ Principal x.source.request.task.leaf.frame.action x.source.request.task.leaf.job.f)

include hx models outer hn

set_option maxHeartbeats 560000 in
theorem orbit_price (O : x.source.request.task.OrbitRows F w) :
    potential (x.source.request.task.OrbitK F w O) + 1 ≤ F.taskPotential := by
  let q := x.source.request.task
  exact transfer_price (q.orbit_equiv F w hn x.live O)
    (q.orbit_nontrivial F w hn x.live O) (x.price hx models outer (q.orbitLabel F w hn O))

theorem orbit_peak :
    peak (x.source.request.task.OrbitFamily F w) + 1 ≤ F.taskPotential := by
  let q := x.source.request.task
  let i := q.orbitBase F w
  have : Nontrivial (q.OrbitK F w i) :=
    Finite.one_lt_card_iff_nontrivial.mp (q.orbit_nontrivial F w hn x.live i)
  have h₀ : 0 ≤ potential (q.OrbitK F w i) := by
    have hm : (1 : ℝ) ≤ GI.Height.mass (q.OrbitK F w i) := by exact_mod_cast GI.Height.mass.pos (q.OrbitK F w i)
    exact add_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hm)
  apply le_sub_iff_add_le.mp
  exact peak_le _ (h₀.trans (le_sub_iff_add_le.mpr (x.orbit_price hx models outer w hn i)))
    (fun O _ => le_sub_iff_add_le.mpr (x.orbit_price hx models outer w hn O))

theorem orbit_step :
    Label.Step (label (x.source.request.task.OrbitFamily F w)) F.taskLabel :=
  step_of_peak (F := F) (K := x.source.request.task.OrbitFamily F w)
    (x.orbit_peak hx models outer w hn)

omit hx hn in
theorem orbit_copy_step (z : GeneratorCoset F.Fiber) (y : (F.originalFrame z).Equation hd k)
    (hy : y.Inside) (v : y.source.request.task.leaf.job.Seed)
    (hv : ¬ Principal y.source.request.task.leaf.frame.action y.source.request.task.leaf.job.f) :
    Label.Step (label (y.source.request.task.OrbitFamily (F.originalFrame z) v)) F.taskLabel :=
  step_of_peak (F := F) (K := y.source.request.task.OrbitFamily (F.originalFrame z) v)
    ((y.orbit_peak hy models outer v hv).trans (F.original_potential z))

end GI.Faithful.Ordinary.Frame.Equation
