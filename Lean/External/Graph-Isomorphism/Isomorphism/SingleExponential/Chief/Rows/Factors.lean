module

public import Isomorphism.SingleExponential.Chief.Complement
public import GITheory.Bound.SingleExponential.Scale
public import Isomorphism.Enumeration.Chief.Rows.Factors
public import Isomorphism.SingleExponential.Chief.Rows.Digits

@[expose] public section

/-!
# Reading the factors of the joint projector

An active label is visible through its retained subset. The spectral
part uses the digit of the same row at each listed line slot.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

open Module GI.FiniteAlgebra

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (nd : Num Γ d)
    (hw : Num Γ (fun i => GI.SingleExponential.workScale (d i))) (main : ∀ _ : α, GI.CFSG.Factors)

include h nd hw

variable (r : ∀ i, Fin ((C i).jointRows (main i)).length) (hr : Num Γ (fun i => (r i).val))

include hr

theorem jointLabelAt (a : ∀ i, (C i).activeSlots)
    (ha : Spectral.At Γ (fun i => (C i).activeRows) a) (k : Fin 4) :
    VisibleLabel Γ C main a
      (fun i => ((C i).atRow (main i) (r i)).simpleLabel (a i) k) := by
  intro β Δ e inc hl v hv
  exact (h.weaken inc).retainedAt (nd.weaken inc) (hw.weaken inc)
    (fun z => main (e z)) (fun z => r (e z)) (hr.weaken inc)
    (fun z => a (e z)) (ha.weaken inc) hl (fun _ => k) (Num.const _ k.val) v hv

theorem lineProductAt :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => ((C i).lineSlots.map fun b =>
        (C i).localMatrix b (((C i).jointRows (main i)).get (r i) (.inr b))).prod) := by
  let l := fun i => (C i).lineSlots.length
  let w := h.liftFin l
  let b := fun z : Σ i, Fin (l i) => (C z.1).lineSlots.get z.2
  have pos := Num.finIndex Γ l
  have digit := w.lineDigitAt (nd.liftFin l) (hw.liftFin l)
    (fun z => main z.1) (fun z => r z.1) (hr.liftFin l) b ⟨Sigma.snd,pos,fun _ => rfl⟩
  exact Spectral.Table.product (h.data.scalarBasis C) h.fourthLength
    (fun i => (M i).fourthRows_spec) (fun i => (C i).lineSlots)
    (fun i j => (C i).localMatrix j (((C i).jointRows (main i)).get (r i) (.inr j)))
    h.lineLength (w.localMatrix b (w.lineAt (j := Sigma.snd) pos) _ digit)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
