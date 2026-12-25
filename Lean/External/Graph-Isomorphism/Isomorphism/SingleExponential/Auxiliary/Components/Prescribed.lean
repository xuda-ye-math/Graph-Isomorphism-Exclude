module

public import GITheory.Auxiliary.SingleExponential.Components.Exact
public import Isomorphism.SingleExponential.Auxiliary.Components.Witness

@[expose] public section

/-!
# Physical witnesses for the endpoint prescriptions

For a queried source label use the independent rectangle test at its
actual destination. The target transfer only needs the identity label.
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

def witnesses (h : q.individual) : Endpoints.Witnesses q.P q.R q.x.val q.y.val where
  src := q.sourcePair h
  tgt z := q.witness (q.original z) (q.desired z) 1 (h.target z)
  source := q.source_pass h
  target z := q.pass _ _ _ (h.target z)

end Comparison

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]

namespace Presented

variable (h : Presented Γ q) (e : ∀ i, (q i).individual)
    {z : ∀ i, (q i).Address} (u : Marked Γ q z)
include h u

theorem src (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Matrices Γ q (fun i => ((q i).witnesses (e i)).src (z i) (g i)) :=
  h.sourcePair g hg e u

theorem tgt :
    Matrices Γ q (fun i => ((q i).witnesses (e i)).tgt (z i)) := by
  have one : Scan.Table Γ (fun i => (q i).u 1) :=
    Word.congr (Scan.Table.identity h.degree) fun i => by simp only [map_one]
  exact h.witness (fun _ => 1) one _ _ (fun i => (e i).target (z i))
    (u.cut h.toView _ h.source) (u.cut h.toView _ h.target)

end Presented

end GI.RAM.Auxiliary.SingleExponential.Components
