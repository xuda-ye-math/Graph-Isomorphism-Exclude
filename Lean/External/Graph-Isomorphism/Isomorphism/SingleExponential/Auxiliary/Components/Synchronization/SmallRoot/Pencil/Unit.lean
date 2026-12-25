module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Implement
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Return
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Maps
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Stages

@[expose] public section

/-!
# Physical transfer from a base unit to the original coordinates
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


variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    {d : Hand}
    {b z u : ∀ i, ((q i).side d).Center}
    {m : α → ℕ} {ρ : ∀ i, RightAction (G i) (Fin (m i))}
    {o : ∀ i, Fin (m i)} {t : ∀ i, Fin (m i) → G i}

theorem returned (h : Known Γ q)
    (L : ∀ i, Place ((q i).side d).motion (b i) (ρ i) (o i) (t i))
    (a : ∀ i, Occurrence ((q i).side d).labels (b i) (t i) (z i))
    (g : ∀ i, G i) (e : ∀ i, ((q i).side d).labels.act (z i) (g i) = u i)
    (s : ∀ i, (Corner (b i))ˣ)
    (hb : Word Γ (fun i => vector (q i).ambient.2 (b i).val.val))
    (hz : Word Γ (fun i => vector (q i).ambient.2 (z i).val.val))
    (hu : Word Γ (fun i => vector (q i).ambient.2 (u i).val.val))
    (ha : Scan.Table Γ (fun i => (q i).u (t i (a i).idx)))
    (hg : Scan.Table Γ (fun i => (q i).u (g i)))
    (ht : Scan.Table Γ (fun i => (q i).u (t i ((ρ i).act (a i).idx (g i)))))
    (hs : Word Γ (fun i => vector ((q i).localBasis d (b i)).2 (s i).val)) :
    Word Γ (fun i => vector ((q i).localBasis d (z i)).2
      ((L i).returned (a i) (e i) (s i) ((q i).localBasis d (z i)).2).val) := by
  let M := fun i => ((q i).side d).motion
  let U := fun i => M i |>.pull (a i).atCenter
  let V := fun i => M i |>.pull (e i)
  have x := h.pull d hb hz _ ha (fun i => (a i).atCenter)
  have y := h.pull d hz hu g hg e
  have w := h.pull d hb hu _ ht (fun i => ((L i).next (a i) (e i)).atCenter)
  have r := BasisRAM.inner (h.toView.localCorner d b hb).algebra s hs
  exact implement_word (f := fun i => (L i).transfer (a i) (e i) (s i))
    (fun i => (L i).transfer_inner (a i) (e i) (s i)) (h.toView.localCorner d z hz).algebra
    ((((BasisRAM.Map.symm V y).thenMap w).thenMap r).thenMap (BasisRAM.Map.symm U x))

end GI.RAM.Auxiliary.SingleExponential.Components.PencilRAM
