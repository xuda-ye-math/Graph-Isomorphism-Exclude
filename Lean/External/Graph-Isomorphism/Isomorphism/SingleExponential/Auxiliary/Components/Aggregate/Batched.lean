module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Display
public import Isomorphism.SingleExponential.Auxiliary.Components.Ideals.Build

@[expose] public section

/-!
# Reading the aggregated prescriptions

After the full color test, compare the two projectors in the same
corner. To obtain the source correction for a label, move the
destination projector back by the displayed algebra equivalence
before performing the comparison.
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

variable (h : Chart Γ q o) (v : Known Γ q)
    {D : ∀ i, Deck (G i)}
    (u : CoverRAM.Display Γ (fun i => (q i).u) D)
    (a : ∀ i, (o i).Index) (ha : Num Γ (fun i => (a i).val))
    (d : Hand)
include h v u ha

variable [∀ i, Finite (G i)] [∀ i, IsSemisimpleRing ((q i).side d).coeff]
    (c : ∀ i, Cluster (q i).V (q i).x.val (q i).y.val d (o i) (a i) (D i))
    (e : ∀ i, (c i).pattern.colors = Set.univ)

theorem batchAt (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val)) :
    AtLeaf Γ q d (fun i => (c i).demand ((q i).localBasis d) (e i)) j := by
  let z := fun i => Aggregate.center d (o i) (a i) (D i) (j i)
  have hz := h.center v.toPresented u a ha j hj d
  have y := v.toView.localCorner d z hz
  have r := h.annihilator v.toPresented u a ha j hj d _ v.source
  have t := h.annihilator v.toPresented u a ha j hj d _ v.target
  have one : Scan.Table Γ (fun i => (q i).u 1) :=
    Word.congr (Scan.Table.identity v.degree) (fun i => by simp only [map_one])
  let p := fun i => ((q i).side d).labels.act_one (z i)
  have k := v.pull d (z := z) (t := z) hz hz (fun _ => 1) one p
  refine ⟨hz,IdealRAM.preserving y.algebra d r (fun i => (c i).pattern.first (j i)),?_⟩
  exact IdealRAM.move y.algebra d r (fun i => (c i).pattern.first (j i))
    y.algebra t (fun i => (c i).pattern.second (j i))
    (fun i => ((q i).side d).motion.pull (p i)) k
    (fun i => (c i).pattern.target (e i) (j i))

theorem batchLabel (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector ((q i).localBasis d (Aggregate.center d (o i) (a i) (D i) (j i))).2
      (((c i).demand ((q i).localBasis d) (e i)).rules.U (j i) (g i)).val) := by
  let k := fun i => (D i).action.act (j i) (g i)
  have hk := u.move j g hj hg
  let z := fun i => Aggregate.center d (o i) (a i) (D i) (j i)
  let w := fun i => Aggregate.center d (o i) (a i) (D i) (k i)
  have hz := h.center v.toPresented u a ha j hj d
  have hw := h.center v.toPresented u a ha k hk d
  have r := h.annihilator v.toPresented u a ha j hj d _ v.source
  have t := h.annihilator v.toPresented u a ha k hk d _ v.source
  let p := fun i => (c i).pattern.step (j i) (g i)
  have b := v.pull d (z := z) (t := w) hz hw g hg p
  exact IdealRAM.move (v.toView.localCorner d z hz).algebra d r
    (fun i => (c i).pattern.first (j i)) (v.toView.localCorner d w hw).algebra t
    (fun i => (c i).pattern.first (k i)) (fun i => ((q i).side d).motion.pull (p i)) b
    (fun i => (c i).pattern.source (e i) (j i) (g i))

theorem batched :
    Listed Γ q d (fun i => (c i).demand ((q i).localBasis d) (e i)) where
  known := v
  action := u.shown
  leaf {_β _Δ f} t := (h.weaken t).batchAt (v.weaken t) (u.weaken t)
    (fun i => a (f i)) (ha.weaken t) d (fun i => c (f i)) (fun i => e (f i))
  label {_β _Δ f} t := (h.weaken t).batchLabel (v.weaken t) (u.weaken t)
    (fun i => a (f i)) (ha.weaken t) d (fun i => c (f i)) (fun i => e (f i))

end Chart
end GI.RAM.Auxiliary.SingleExponential.Components
