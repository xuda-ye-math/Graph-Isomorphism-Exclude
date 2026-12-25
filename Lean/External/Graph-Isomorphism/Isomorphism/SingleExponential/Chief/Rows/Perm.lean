module

public import Isomorphism.SingleExponential.Chief.Complement
public import GITheory.Bound.SingleExponential.Scale
public import Isomorphism.Enumeration.Chief.Rows.Perm
public import Isomorphism.SingleExponential.Chief.Rows.Move

@[expose] public section

/-!
# Permutation tables on the ordered joint labels

For every source and candidate target, check all active and spectral
axes. The graph of the permutation then determines the output table.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

open LabelScheme

private theorem every {α : Type} {Γ : Context α} {X : α → Type} {xs : ∀ i, List (X i)}
    (P : ∀ i, X i → Prop) (hs : ∀ i, Listing (xs i))
    (hn : Num Γ (fun i => (xs i).length))
    (hp : Num (Γ.bindFin fun i => (xs i).length)
      (fun z => bit (P z.1 ((xs z.1).get z.2)))) :
    Num Γ (fun i => bit (∀ x, P i x)) := by
  apply (bit_forall (q := fun i j => P i ((xs i).get j)) hn hp).congr
  intro i
  exact congrArg bit (propext (Equiv.forall_congr_right (hs i).orderEquiv))

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (nd : Num Γ d)
    (hw : Num Γ (fun i => GI.SingleExponential.workScale (d i))) (main : ∀ _ : α, GI.CFSG.Factors)

include h nd hw

variable (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))

include hg

section

variable (r s : ∀ i, Fin ((C i).jointRows (main i)).length)
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val))

include hr hs

theorem activeComparisonsAt :
    Num Γ (fun i => bit (∀ a, (C i).activeTestAt (main i) (r i) (s i) (g i) a)) := by
  let l := fun i => (C i).activeRows.length
  apply every (fun i => (C i).activeTestAt (main i) (r i) (s i) (g i))
    (fun i => (C i).activeRows_spec) h.activeLength
  exact (h.liftFin l).compareActiveAt (nd.liftFin l) (hw.liftFin l)
    (fun z => main z.1) (fun z => g z.1) (hg.liftFin l) (fun z => r z.1) (fun z => s z.1)
    (hr.liftFin l) (hs.liftFin l) (fun z => (C z.1).activeRows.get z.2)
    ⟨Sigma.snd,Num.finIndex Γ l,fun _ => rfl⟩

theorem spectralComparisonsAt :
    Num Γ (fun i => bit (∀ b, (C i).lineTestAt (main i) (r i) (s i) (g i) b)) := by
  let l := fun i => (C i).lineSlots.length
  let w := h.liftFin l
  let b := fun z : Σ i, Fin (l i) => (C z.1).lineSlots.get z.2
  have pos := Num.finIndex Γ l
  have hb : Spectral.At (Γ.bindFin l) (fun z => (C z.1).lineSlots) b :=
    ⟨Sigma.snd,pos,fun _ => rfl⟩
  have src := w.lineDigitAt (nd.liftFin l) (hw.liftFin l)
    (fun z => main z.1) (fun z => r z.1) (hr.liftFin l) b hb
  have dst := w.lineDigitAt (nd.liftFin l) (hw.liftFin l)
    (fun z => main z.1) (fun z => s z.1) (hs.liftFin l) b hb
  apply every (fun i => (C i).lineTestAt (main i) (r i) (s i) (g i))
    (fun i => (C i).lineSlots_spec) h.lineLength
  exact w.lineComparison b (w.lineAt (j := Sigma.snd) pos) (fun z => g z.1) (hg.liftFin l)
    (fun z => ((C z.1).jointRows (main z.1)).get (r z.1) (.inr (b z)))
    (fun z => ((C z.1).jointRows (main z.1)).get (s z.1) (.inr (b z))) src dst

theorem jointImageAt : Num Γ (fun i => bit
    (((C i).orderedChart (main i)).labels.toPerm (g i) (r i) = s i)) := by
  have hinv : Scan.Table Γ (fun i => u i (g i)⁻¹) := by
    apply Word.congr (hg.inv h.data.degree)
    intro i
    simp only [map_inv]
  apply (bit_and
    (h.activeComparisonsAt nd hw main (fun i => (g i)⁻¹) hinv r s hr hs)
    (h.spectralComparisonsAt nd hw main (fun i => (g i)⁻¹) hinv r s hr hs)).congr
  intro i
  exact congrArg bit (propext ((C i).joint_test (main i) (r i) (s i) (g i)).symm)

end

theorem jointPermAt : Scan.Table Γ (fun i =>
    ((C i).orderedChart (main i)).labels.toPerm (g i)) := by
  apply recover (m := fun i => ((C i).jointRows (main i)).length) _ (h.jointCountAt nd hw main)
  intro β Δ e inc r s hr hs
  exact (h.weaken inc).jointImageAt (nd.weaken inc) (hw.weaken inc)
    (fun z => main (e z)) (fun z => g (e z)) (Word.weaken hg inc) r s hr hs

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
