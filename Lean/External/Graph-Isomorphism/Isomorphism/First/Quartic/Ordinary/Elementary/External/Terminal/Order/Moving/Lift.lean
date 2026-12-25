module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Algebra
public import GIMachine.Quartic.Affine.Spectral.Moves

@[expose] public section

/-!
# A lift of one local permutation on the native space

The prime-field kernel basis is ordered by elimination. Reading the
first row gives the selected nonzero operator. We can therefore read
each entry over the native field in the original ambient basis.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)


open GI.FiniteAlgebra GI.Vector.Coordinates GI.RAM.Quartic.Spectral
open GI.Vector.Coordinates.ChiefSection.Action GI.ChiefStep

private theorem first_eq {A : Type} [Zero A] {xs : List A} (h : 0 < xs.length) :
    xs.get ⟨0,h⟩ = xs.headD 0 := by
  cases xs with
  | nil => contradiction
  | cons => rfl

variable [∀ i, Nontrivial (M i).V]
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)
    (g : ∀ i, SlotOrbit.Fix (C i).activePerm (a i))
    (hg : Scan.Table Γ (fun i => u i (g i).val))

include h ha hg

set_option maxHeartbeats 750000 in
theorem activeImplementation : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests
    ((C i).activeImplementation (a i) (g i))) := by
  have hinv : Scan.Table Γ (fun i => u i (g i).val⁻¹) := by
    apply Word.congr (hg.inv h.data.degree)
    intro i
    simp only [map_inv]
  have hp := h.data.endPack (fun i => (M i).action.act (g i).val)
    (h.data.evaluate (fun i => (h.view i).faithful) (fun i => (g i).val) hg).1
  have hn := h.data.endPack (fun i => (M i).action.act (g i).val⁻¹)
    (h.data.evaluate (fun i => (h.view i).faithful) (fun i => (g i).val⁻¹) hinv).1
  let b := fun i => (C i).activeAlgebra (a i)
  let ds := fun i => (M i).coords.endomorphisms.tests
  let k := fun i => kernelRows (b i)
    (liftTests (M i).action (g i).val (b i) (M i).coords.endomorphisms)
  let l := fun i => echelon (k i) (ds i)
  have hk := h.data.liftKernel (fun i => (g i).val) hp hn b (h.activeAlgebra a ha)
  have hw := Elimination.echelon ds k h.data.prime h.data.endWidth hk
  have eq : ∀ i, (C i).activeImplementation (a i) (g i) = (l i).headD 0 := by
    intro i
    unfold GI.Vector.Affine.Frame.Chief.activeImplementation selected solveLift
    rw [Query.run_bind,RowProgram.kernel_run,RowProgram.extract_run]
  have hl : ∀ i, 0 < (l i).length := by
    intro i
    by_contra! hn
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    apply ((C i).activeImplementation_spec (a i) (g i)).1
    rw [eq,he]
    rfl
  apply (Elimination.row_at (xs := l) (cs := ds) h.data.endWidth hw
    (i := fun i => ⟨0,hl i⟩) (Num.const Γ 0)).congr
  intro i
  rw [first_eq,eq]

theorem activeLift : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests
    (((C i).activeLift (a i) (g i)).restrictScalars (ZMod (p i)))) := by
  apply (h.activeImplementation a ha g hg).congr
  intro i
  rw [GI.Vector.Affine.Frame.Chief.activeLift_read]

theorem activeLiftMatrix :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).ambientRows)
      (fun i => LinearMap.toMatrixAlgEquiv (M i).ambientBasis ((C i).activeLift (a i) (g i))) := by
  have hp := h.activeLift a ha g hg
  apply Spectral.Table.make (h.data.scalarBasis C) (h.data.ambientLength C)
  intro β Δ e inc r s hr hs
  have w := h.data.pull e inc.port inc.value
  exact (w.nativeChart (fun z => C (e z))).matrix_entry w.basis
    (T := fun z => (C (e z)).activeLift (a (e z)) (g (e z))) (hp.weaken inc)
    (r := r) (s := s) (At.fin hr) (At.fin hs)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

