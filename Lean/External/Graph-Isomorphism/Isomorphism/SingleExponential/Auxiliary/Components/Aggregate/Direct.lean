module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Display
public import Isomorphism.SingleExponential.Auxiliary.Components.Prescribed

@[expose] public section

/-!
# Reading the direct prescriptions

The projected algebra is the previously computed linear preimage.
At a displayed source label or at the identity target, read the
appropriate comparison matrix and convert it into a correction.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Covering

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, Finite (W i)]
variable [∀ i, DecidableEq (W i)]
variable {o : ∀ i, (q i).Orbit}
variable [∀ i, DecidableEq (G i)]

namespace Chart

variable (h : Chart Γ q o) (v : Known Γ q) (a : ∀ i, (o i).Index)
    (d : Hand) (e : ∀ i, (q i).individual)
    (b : ∀ i, loss d (o i) (a i) (q i).x.val)
include h v

theorem directAt (j : ∀ i, (o i).Index) (hj : Num Γ (fun i => (j i).val)) :
    AtLeaf Γ q d (fun i => directLeaves d (o i) (a i) ((q i).witnesses (e i)) (b i)) j := by
  have z := h.point j hj
  have t := v.toPresented.tgt e z
  have one : Scan.Table Γ (fun i => (q i).u 1) :=
    Word.congr (Scan.Table.identity v.degree) (fun i => by simp only [map_one])
  cases d
  · refine ⟨z.right,z.rightK v.toView,?_⟩
    exact v.correction .right (z := fun i => ((o i).addr (j i)).2) z.right
      (fun _ => 1) one (fun i => (((q i).witnesses (e i)).tgt ((o i).addr (j i))).1) t.1
      (fun i => (((q i).witnesses (e i)).target ((o i).addr (j i))).right)
  · refine ⟨z.left,z.leftK v.toView,?_⟩
    exact v.correction .left (z := fun i => ((o i).addr (j i)).1) z.left
      (fun _ => 1) one (fun i => (((q i).witnesses (e i)).tgt ((o i).addr (j i))).2) t.2
      (fun i => (((q i).witnesses (e i)).target ((o i).addr (j i))).left)

theorem directLabel (j : ∀ i, (o i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector ((q i).localBasis d (parent d (o i) (j i))).2
      ((directLeaves d (o i) (a i) ((q i).witnesses (e i)) (b i)).rules.U (j i) (g i)).val) := by
  have z := h.point j hj
  have t := v.toPresented.src e z g hg
  cases d
  · exact v.correction .right (z := fun i => ((o i).addr (j i)).2) z.right g hg
      (fun i => (((q i).witnesses (e i)).src ((o i).addr (j i)) (g i)).1) t.1
      (fun i => (((q i).witnesses (e i)).moves (o i) (j i) (g i)).right)
  · exact v.correction .left (z := fun i => ((o i).addr (j i)).1) z.left g hg
      (fun i => (((q i).witnesses (e i)).src ((o i).addr (j i)) (g i)).2) t.2
      (fun i => (((q i).witnesses (e i)).moves (o i) (j i) (g i)).left)

theorem direct :
    Listed Γ q d (fun i => directLeaves d (o i) (a i) ((q i).witnesses (e i)) (b i)) := by
  exact ⟨v,h.shown v.toPresented,
      fun {β Δ f} u => (h.weaken u).directAt (v.weaken u) (fun i => a (f i)) d
        (fun i => e (f i)) (fun i => b (f i)),
      fun {β Δ f} u => (h.weaken u).directLabel (v.weaken u) (fun i => a (f i)) d
        (fun i => e (f i)) (fun i => b (f i))⟩

end Chart
end GI.RAM.Auxiliary.SingleExponential.Components
