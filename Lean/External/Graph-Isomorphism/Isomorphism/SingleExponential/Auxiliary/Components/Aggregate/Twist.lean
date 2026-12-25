module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Motion

@[expose] public section

/-!
# Displaying the defect of two arbitrary label lifts

The twist is the correction of the physical product at the product
label. The identity correction is obtained by the same operation
on the ambient identity matrix.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, Finite (W i)]

namespace Known

variable (h : Known Γ q) (d : Hand) {z : ∀ i, ((q i).side d).Center}
    (hz : Word Γ (fun i => vector (q i).ambient.2 (z i).val.val))

include h hz

theorem identity :
    Word Γ (fun i => vector ((q i).localBasis d (z i)).2
      (((q i).side d).motion.unit (z i)).val) := by
  have e : Scan.Table Γ (fun i => (q i).u 1) :=
    Word.congr (Scan.Table.identity h.degree) (fun i => by simp only [map_one])
  exact h.correction d (z := z) hz (fun _ => 1) e (fun _ => 1) h.algebra.one (fun i => ((q i).side d).identity)

omit h hz in
private theorem twist_eq {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] (P : Family F G W) {g k : G} {i j l : P.Center}
    (e : P.labels.act i g = j) (f : P.labels.act j k = l) :
    P.correction i (P.times (P.base g) (P.base k)) = P.motion.twist e f := rfl

theorem twist {t w : ∀ i, ((q i).side d).Center}
    (g k : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => (q i).u (g i)))
    (hk : Scan.Table Γ (fun i => (q i).u (k i)))
    (e : ∀ i, ((q i).side d).labels.act (z i) (g i) = t i)
    (f : ∀ i, ((q i).side d).labels.act (t i) (k i) = w i) :
    Word Γ (fun i => vector ((q i).localBasis d (z i)).2
      (((q i).side d).motion.twist (e i) (f i)).val) := by
  have p : Scan.Table Γ (fun i => (q i).u (g i * k i)) :=
    Word.congr (hg.mul hk h.degree) (fun i => by simp only [map_mul])
  have r := h.correction d (z := z) hz (fun i => g i * k i) p
    (fun i => ((q i).side d).lift (g i) * ((q i).side d).lift (k i))
    (h.algebra.mul (fun i => (((q i).side d).lift (g i)).val)
      (fun i => (((q i).side d).lift (k i)).val) (h.atLabel d g hg) (h.atLabel d k hk))
    (fun i => ((q i).side d).times (((q i).side d).base (g i)) (((q i).side d).base (k i)))
  exact r.congr fun i => congrArg (fun a : (Corner (z i))ˣ => vector ((q i).localBasis d (z i)).2 a.val)
    (twist_eq ((q i).side d) (e i) (f i))

end Known

end GI.RAM.Auxiliary.SingleExponential.Components
