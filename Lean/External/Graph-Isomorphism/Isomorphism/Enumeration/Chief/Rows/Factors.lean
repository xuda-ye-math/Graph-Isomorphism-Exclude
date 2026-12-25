module

public import Isomorphism.Enumeration.Chief.Rows.Read
public import Isomorphism.Enumeration.Chief.Active.Subset
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Matrix
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Diagonal.Power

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

include h in
omit [∀ i, Nontrivial (M i).V] [∀ i, DecidableEq (P i)] in
theorem nativeTable (T : ∀ i, End (M i).powerBase.K (M i).V)
    (ht : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests
      ((T i).restrictScalars (ZMod (p i))))) :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).ambientRows)
      (fun i => LinearMap.toMatrixAlgEquiv (M i).ambientBasis (T i)) := by
  apply Spectral.Table.make (h.data.scalarBasis C) (h.data.ambientLength C)
  intro β Δ e inc r s hr hs
  have w := h.data.pull e inc.port inc.value
  exact (w.nativeChart (fun z => C (e z))).matrix_entry w.basis
    (T := fun z => T (e z)) (ht.weaken inc) (r := r) (s := s)
    (Spectral.At.fin hr) (Spectral.At.fin hs)

include h in
theorem rowTensor (main : ∀ _ : α, GI.CFSG.Factors)
    (r : ∀ i, Fin ((C i).jointRows (main i)).length) (a : ∀ i, (C i).activeSlots)
    (known : ∀ k : Fin 4, Spectral.Table Γ (fun i => (C i).scalarBasis)
      (fun i => (M i).ambientRows) (fun i => (C i).activeMatrixAt (main i) (r i) (a i) k)) :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis
        ((C i).rowActive (main i) (r i) (a i))) := by
  have f := h.data.scalarBasis C
  have n := h.data.ambientLength C
  have n₂ := Spectral.productLength n n
  have left := Spectral.Table.tensor f n n (known 0) (known 1)
  have right := Spectral.Table.tensor f n n (known 2) (known 3)
  apply Word.congr (Spectral.Table.tensor f n₂ n₂ left right)
  intro i
  exact congrArg (Spectral.encode (C i).scalarBasis (M i).fourthRows)
    ((C i).activeMatrixAt_four (main i) (r i) (a i)).symm

variable (hd : ∀ i, 5 ≤ d i) (nd : Num Γ d)
    (hw : Num Γ (fun i => GI.Enumeration.workScale (d i))) (main : ∀ _ : α, GI.CFSG.Factors)

include h hd nd hw

variable (r : ∀ i, Fin ((C i).jointRows (main i)).length) (hr : Num Γ (fun i => (r i).val))

include hr

theorem labelAt (a : ∀ i, (C i).activeSlots)
    (ha : Spectral.At Γ (fun i => (C i).activeRows) a) (k : Fin 4) :
    VisibleLabel Γ C main a
      (fun i => ((C i).atRow (main i) (r i)).simpleLabel (a i) k) := by
  intro β Δ e inc hl v hv
  exact (h.weaken inc).retained (fun z => hd (e z)) (nd.weaken inc) (hw.weaken inc)
    (fun z => main (e z)) (fun z => r (e z)) (hr.weaken inc)
    (fun z => a (e z)) (ha.weaken inc) hl (fun _ => k) (Num.const _ k.val) v hv

theorem lineProduct :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => ((C i).lineSlots.map fun b =>
        (C i).localMatrix b (((C i).jointRows (main i)).get (r i) (.inr b))).prod) := by
  let l := fun i => (C i).lineSlots.length
  let w := h.liftFin l
  let b := fun z : Σ i, Fin (l i) => (C z.1).lineSlots.get z.2
  have pos := Num.finIndex Γ l
  have digit := w.lineDigit (fun z => hd z.1) (nd.liftFin l) (hw.liftFin l)
    (fun z => main z.1) (fun z => r z.1) (hr.liftFin l) b ⟨Sigma.snd,pos,fun _ => rfl⟩
  exact Spectral.Table.product (h.data.scalarBasis C) h.fourthLength
    (fun i => (M i).fourthRows_spec) (fun i => (C i).lineSlots)
    (fun i j => (C i).localMatrix j (((C i).jointRows (main i)).get (r i) (.inr j)))
    h.lineLength (w.localMatrix b (w.lineAt (j := Sigma.snd) pos) _ digit)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
