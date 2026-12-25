module

public import Isomorphism.Enumeration.Chief.Active.Subset
public import GIMachine.First.Affine.Single.Letters.Sign
public import GIMachine.First.Atom.Probe.Lists
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Recognizing words on the complement

Test parity from the natural permutation, and require that every
retained letter is fixed. The scan keeps the original list order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.Enumeration GI.FiniteAlgebra Module

variable (hd : ∀ i, 5 ≤ d i) (nd : Num Γ d) (hw : Num Γ (fun i => workScale (d i)))
    (main : ∀ _ : α, GI.CFSG.Factors) (hl : ∀ i, (C i).needsLetters (a i))


open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall)
open GI.RAM.First.Affine.Single.Letters GI.Tables.Label.Letters

variable {n : α → ℕ} {B : ∀ i, Finset (Fin (n i))}

theorem VisibleSubset.weaken {β : Type} {Δ : Context β} {e : β → α}
    (hB : VisibleSubset Γ B) (r : Inclusion Γ Δ e) :
    VisibleSubset Δ (n := fun z => n (e z)) (fun z => B (e z)) := by
  intro γ Θ f s v hv
  exact hB (fun w => e (f w)) ⟨s.port ∘ r.port,fun i w =>
    (s.value (r.port i) w).trans (r.value i (f w))⟩ v hv

theorem VisibleSubset.liftFin (hB : VisibleSubset Γ B) (k : α → ℕ) :
    VisibleSubset (Γ.bindFin k) (n := fun z => n z.1) (fun z => B z.1) :=
  hB.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem evenPermutation (hn : Num Γ n) {f : ∀ i, Perm (n i)} (hf : Scan.Table Γ f) :
    Num Γ (fun i => bit ((f i).sign = 1)) := by
  have hv := orientation_num hn hf (j := fun _ => 0) (Num.const _ 0)
  apply (bit_eq_num hv (Num.const _ 0)).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · intro hv
    have he : signCode ((f i).sign * signCode.symm 0) = 0 := Fin.ext hv
    exact mul_right_cancel (signCode.injective
      (he.trans (by rw [one_mul,signCode.apply_symm_apply])))
  intro he
  rw [he,one_mul,signCode.apply_symm_apply]
  rfl

theorem VisibleSubset.test (hB : VisibleSubset Γ B) (hn : Num Γ n)
    {f : ∀ i, Perm (n i)} (hf : Scan.Table Γ f) :
    Num Γ (fun i => bit ((f i).sign = 1 ∧ ∀ j ∈ B i, f i j = j)) := by
  apply bit_and (evenPermutation hn hf)
  apply bit_forall (q := fun i j => j ∈ B i → f i j = j) hn
  have hj := Num.finIndex Γ n
  have hb := hB (Δ := Γ.bindFin n) Sigma.fst ⟨some,fun _ _ => rfl⟩ Sigma.snd hj
  have he := bit_eq_num ((hf.liftFin n).apply (j := Sigma.snd) hj) hj
  apply (bit_not (bit_and hb (bit_not he))).congr
  intro z
  exact congrArg bit (propext (by simp [Fin.val_inj]))

theorem filterTables {Y : α → Type} (l : ∀ i, List (Y i)) (f : ∀ i, Y i → Perm (n i))
    (q : ∀ i, Y i → Bool) (hn : Num Γ n) (hw : PermList Γ (fun i => (l i).map (f i)))
    (hq : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (q z.1 ((l z.1).get z.2) = true))) :
    PermList Γ (fun i => ((l i).filter (q i)).map (f i)) := by
  have h := Atom.Probe.singleIf (p := fun z => q z.1 ((l z.1).get z.2) = true)
    (Atom.Probe.entries (l := l) (f := f) hw hn) hq
  apply Word.congr (Atom.Probe.collect (l := l)
    (fun i y => if q i y then [f i y] else []) (Atom.Probe.count (l := l) (f := f) hw) h)
  intro i
  simp only [Atom.Probe.filter_eq]

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
