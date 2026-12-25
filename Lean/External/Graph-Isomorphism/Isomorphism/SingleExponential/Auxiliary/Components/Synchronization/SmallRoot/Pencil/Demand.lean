module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Unit
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Demand
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Pencils
public import Isomorphism.SingleExponential.Auxiliary.Operators.Checks
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Root

@[expose] public section

/-!
# Displaying the descended demand
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.PencilRAM

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber


variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    {d : Hand}
    {A : ∀ i, (q i).DemandAt d}
    {D E : ∀ i, Deck (G i)}

variable (h : Listed Γ q d A) (v : CoverRAM.Display Γ (fun i => (q i).u) D)
    (w : CoverRAM.Display Γ (fun i => (q i).u) E)
    (L : ∀ i, Place ((q i).side d).motion ((A i).c (A i).first)
      (D i).action (deckBase (D i)) (D i).rep)
    (hu : ∀ i, UnitBase (D i)) (hJ : ∀ i, (E i).J ≤ centerStab (A i))
    (B : ∀ i, Pencils (A i) (Fintype.card (X i)))
    {Q : ∀ i, Question (baseAnchor (L i) (centerFiber (A i)) (B i))}
    (U : ∀ i, GI.Auxiliary.SingleExponential.Operators.Relaxation
      (L i).chart (Q i) (source (centerFiber (A i)) (B i) (D i).rep)
        (target (centerFiber (A i)) (B i) (D i).rep))
    (good : ∀ i, Natural (Q i))

include h v w in
set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 90000 in
theorem listed
    (native : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ a : ∀ i, (D (e i)).Index, Num Δ (fun i => (a i).val) →
        AnchorRAM.Native Δ (fun i => (q (e i)).u)
          (fun i => ((q (e i)).localBasis d ((A (e i)).c (A (e i)).first)).2)
          (fun _ _ => LinearMap.id)
          (fun i => ((Q (e i)).D (source (centerFiber (A (e i))) (B (e i))
            (D (e i)).rep (a i))).restrictScalars (ZMod (p (e i))))
          (fun i => (U (e i)).U (a i)) (fun i => (U (e i)).V (a i))) :
    Listed Γ q d (fun i => demand (A i) (L i) (hu i) (E i) (hJ i) ((q i).localBasis d)
      (B i) (U i) (good i)) where
  known := h.known
  action := w.shown
  leaf := by
    intro β Δ e f j hj
    let z := fun i => point (A (e i)) (L (e i)) (E (e i)) (hu (e i)) (j i)
    have a := h.weaken f
    have r := v.weaken f
    have s := w.weaken f
    have hb := (a.atRow (fun i => (A (e i)).first) (Num.const Δ 0)).center
    have hc := Synchronization.Tree.deckCenterWord a s j hj
    have hz : Num Δ (fun i => (z i).idx.val) :=
      r.shown.act (fun i => deckBase (D (e i))) (Num.const Δ 0) _ (s.rep j hj)
    have ht := r.rep (fun i => (z i).idx) hz
    have y := native f (fun i => (z i).idx) hz
    refine ⟨hc,?_,?_⟩
    · have hv := a.known.pull d hb hc _ ht (fun i => (z i).atCenter)
      have hx := Arrows.preimage hv y.kernel
      exact hx
    have one : Scan.Table Δ (fun i => (q (e i)).u 1) :=
      Word.congr (Scan.Table.identity a.known.degree) fun i => by simp only [map_one]
    have hu := returned a.known (fun i => L (e i)) z (fun _ => 1)
      (fun i => ((q (e i)).side d).labels.act_one _)
      (fun i => (U (e i)).V (z i).idx) hb hc hc ht one
      (r.rep _ (r.shown.act _ hz _ one)) y.target
    exact hu
  label := by
    intro β Δ e f j hj g hg
    let z := fun i => point (A (e i)) (L (e i)) (E (e i)) (hu (e i)) (j i)
    have a := h.weaken f
    have r := v.weaken f
    have s := w.weaken f
    have hb := (a.atRow (fun i => (A (e i)).first) (Num.const Δ 0)).center
    have hc := Synchronization.Tree.deckCenterWord a s j hj
    have hk := Synchronization.Tree.deckCenterWord a s _ (s.shown.act j hj g hg)
    have hz : Num Δ (fun i => (z i).idx.val) :=
      r.shown.act (fun i => deckBase (D (e i))) (Num.const Δ 0) _ (s.rep j hj)
    have ht := r.rep (fun i => (z i).idx) hz
    have y := native f (fun i => (z i).idx) hz
    have hu := returned a.known (fun i => L (e i)) z g
      (fun i => (deckCenter_equivariant (A (e i)) (hJ (e i)) (j i) (g i)).symm)
      (fun i => (U (e i)).U (z i).idx (g i)) hb hc hk ht hg
      (r.rep _ (r.shown.act _ hz g hg)) (y.atLabel (e := id) ⟨id,fun _ _ => rfl⟩ g hg).1
    exact hu

end GI.RAM.Auxiliary.SingleExponential.Components.PencilRAM
