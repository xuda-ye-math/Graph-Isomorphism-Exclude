module

public import Isomorphism.SingleExponential.Auxiliary.Components.Prescribed

@[expose] public section

/-!
# Evaluated sections before moving-center tests

The input records lifts only for the listed generators. Refresh both
sections by the lifted Schreier calculation so that the lift, its
inverse and the corresponding correction are available at every
subsequent label. This changes neither addresses nor solutions.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] (q : Comparison p G X W)

def calibrate : Comparison p G X W where
  D := q.D
  π := q.π
  inj := q.inj
  gens := q.gens
  top := q.top
  P := q.P.refresh (q.evaluated q.P) (q.allowed q.P)
  R := q.R.refresh (q.evaluated q.R) (q.allowed q.R)
  first := q.first
  second := q.second
  V := q.V
  invariant := q.invariant.refresh _ _ (q.allowed q.P) (q.allowed q.R)
  x := q.x
  y := q.y
  ambient := q.ambient
  vBasis := q.vBasis
  aBasis := q.aBasis
  bBasis := q.bBasis

theorem calibrated_solutions (x y : W) :
    solutions q.calibrate.P q.calibrate.R x y = solutions q.P q.R x y :=
  refreshed _ _ (q.allowed q.P) (q.allowed q.R) x y

theorem calibrated_goal : q.calibrate.goal = q.goal :=
  q.calibrated_solutions _ _

theorem calibrated_move (z : q.Address) (g : G) : q.calibrate.move z g = q.move z g := by
  apply Prod.ext
  · exact (q.calibrate.R.sends (q.calibrate.R.base g)).mpr (q.R.slide (q.allowed q.R g) z.1)
  · exact (q.calibrate.P.sends (q.calibrate.P.base g)).mpr (q.P.slide (q.allowed q.P g) z.2)

theorem calibrated_individual (h : q.individual) : q.calibrate.individual := by
  constructor
  · intro z g
    change g ∈ solutions q.calibrate.P q.calibrate.R (q.original z)
      (q.original (q.calibrate.move z g))
    erw [q.calibrated_move z g,q.calibrated_solutions]
    exact h.source z g
  · intro z
    rw [q.calibrated_solutions]
    exact h.target z

end Comparison

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]

namespace Presented

variable (h : Presented Γ q)
include h

theorem calibrate : Presented Γ (fun i => (q i).calibrate) := by
  refine ⟨⟨h.algebra,h.space,h.first,h.second,h.source,h.target,?_,?_⟩,h.degree,h.labels⟩
  · exact h.evaluations _ h.pLifts (fun i => (q i).gens) (fun _ => id) h.labels
  · exact h.evaluations _ h.rLifts (fun i => (q i).gens) (fun _ => id) h.labels

variable (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i)))
include hg

theorem calibratedP :
    Word Γ (fun i => vector (q i).ambient.2 ((q i).calibrate.P.lift (g i)).val) :=
  h.evaluated _ h.pLifts g hg

theorem calibratedR :
    Word Γ (fun i => vector (q i).ambient.2 ((q i).calibrate.R.lift (g i)).val) :=
  h.evaluated _ h.rLifts g hg

end Presented

end GI.RAM.Auxiliary.SingleExponential.Components
