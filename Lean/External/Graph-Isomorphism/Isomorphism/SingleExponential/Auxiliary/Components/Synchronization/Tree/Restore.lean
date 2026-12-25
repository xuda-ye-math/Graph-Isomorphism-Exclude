module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Packet

@[expose] public section

/-!
# Recovering arbitrary label corrections from a level record

Recovering the generator tags and the occurrence deck suffices to
implement the new section on any query. The proof uses only the
provided word, including after an extension of the input context.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
variable [∀ i, DecidableEq (G i)]

theorem seedWords_read (h : Known Γ q)
    (w : Word Γ (fun i => seedWords (q i) (A i))) :
    Lift.Tagged Γ (fun i => bundleModel (q i) (A i))
      (fun i => (q i).gens.map (Leaves.Bundle.chosen (A i).rules)) where
  labels := by
    apply Word.congr h.labels
    intro i
    simp only [List.map_map, Lift.Model.label, Function.comp_def, bundleModel, Lifts.view_act]
    rfl
  tags := w

theorem sectionWord (h : Skeleton Γ q d A)
    (w : Word Γ (fun i => seedWords (q i) (A i)))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => bundleWord (q i) (A i) (bundleAt (q i) (A i) (g i))) := by
  apply Lift.sift h.operations (seedWords_read h.known w) g
  exact Word.congr hg fun i => congrArg (Codec.permutation _).put
    (DFunLike.congr_fun (Lifts.view_act (q i).u (q i).faithful).symm (g i))

theorem restore (h : Skeleton Γ q d A)
    (w : Word Γ (fun i => seedWords (q i) (A i))) :
    Listed Γ q d (fun i => recover (q i) (A i)) where
  known := h.known
  action := h.action
  leaf f j hj := by
    have l := h.leaf f j hj
    exact ⟨l.center, l.kernel, l.transfer⟩
  label f j hj g hg := Skeleton.readRow
    (sectionWord (h.weaken f) (w.weaken f) g hg) j hj

/-- The occurrence action and corner locations are reconstructed from the tree. -/
theorem record_read (h : Known Γ q)
    (act : CoverRAM.Action Γ (fun i => (q i).u) (fun i => (A i).action))
    (center : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, (A (e i)).Index, Num Δ (fun i => (j i).val) →
      Word Δ (fun i => vector (q (e i)).ambient.2 ((A (e i)).c (j i)).val.val))
    (w : Word Γ (fun i => record (q i) (A i))) :
    Listed Γ q d (fun i => recover (q i) (A i)) := by
  have pair := First.Labels.readPair w
  refine restore ⟨h, act, ?_⟩ pair.2
  intro β Δ e inc j hj
  exact leafWord_read (h.weaken inc) j (center inc j hj)
    (unpackRow (pair.1.weaken inc) j hj)

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
