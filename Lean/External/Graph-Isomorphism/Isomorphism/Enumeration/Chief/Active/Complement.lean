module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Lift
public import Isomorphism.Enumeration.Chief.Active.Filter
public import Isomorphism.Enumeration.Chief.Active.Systems
public import GIMachine.Quartic.Solvable.Inspect.Compare

@[expose] public section

/-!
# The visible complementary action

Read the representative words fixing the specified letters, then
recover their action matrices and form the equalizer. A nonzero
projector detects a proper quotient whenever the complement is perfect.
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


variable (B : ∀ i, Finset ((C i).lettersOf (a i) (main i) (hl i)))
    (hB : VisibleSubset Γ B)

theorem filterEven {Y : α → Type} {m n : α → ℕ} (s : ∀ i, List (Y i))
    (f : ∀ i, Y i → Perm (m i)) (g : ∀ i, Y i → Perm (n i))
    (b : ∀ i, Finset (Fin (n i))) (q : ∀ i, Y i → Bool)
    (hq : ∀ i y, q i y = true ↔ (g i y).sign = 1 ∧ ∀ j ∈ b i, g i y j = j)
    (hm : Num Γ m) (hn : Num Γ n)
    (hs : PermList Γ (fun i => (s i).map (f i))) (hb : VisibleSubset Γ b)
    (ht : Scan.Table (Γ.bindFin fun i => (s i).length)
      (fun z => g z.1 ((s z.1).get z.2))) :
    PermList Γ (fun i => ((s i).filter (q i)).map (f i)) := by
  let k := fun i => (s i).length
  have hv : VisibleSubset (Γ.bindFin k) (fun z => b z.1) := by
    intro β Δ e r v hv
    exact hb (fun w => (e w).1) ⟨r.port ∘ some,fun i w => r.value (some i) w⟩ v hv
  have htest := VisibleSubset.test (Γ := Γ.bindFin k) (n := fun z => n z.1)
    (B := fun z => b z.1) (f := fun z => g z.1 ((s z.1).get z.2)) hv (hn.liftFin k) ht
  have hq : Num (Γ.bindFin k) (fun z => bit (q z.1 ((s z.1).get z.2) = true)) := by
    apply htest.congr
    intro z
    rw [hq]
  exact filterTables s f q hm hs hq

include h ha hd nd hw hB

theorem complementWords : PermList Γ (fun i =>
    ((C i).complementWords (main i) (a i) (hl i) (B i)).map (fun g => u i g.val)) := by
  let s := fun i => (C i).activeRepresentatives (a i)
  let f := fun i (g : (C i).slotFix (a i)) => u i g.val
  let k := fun i => (s i).length
  have hs := h.activeRepresentatives a ha hd nd hw main
  let g := fun z : Σ i, Fin (k i) => (s z.1).get z.2
  have hg := Atom.Probe.entries (l := s) (f := f) hs h.data.degree
  have ht := (h.liftFin k).letterPerm (fun z => a z.1) (ha.liftFin k) (nd.liftFin k)
    (hw.liftFin k) (fun z => main z.1) (fun z => hl z.1) g hg
  have hn := h.letterCount a ha nd hw main hl
  let q := fun i (g : (C i).slotFix (a i)) =>
    decide (((C i).letterPerm (a i) (main i) (hl i) g).sign = 1 ∧
      ∀ j ∈ B i, (C i).letterPerm (a i) (main i) (hl i) g j = j)
  exact filterEven s f (fun i => (C i).letterPerm (a i) (main i) (hl i)) B q
    (fun _ _ => decide_eq_true_iff) h.data.degree hn hs hB ht

theorem complementList : Word Γ (fun i => Elimination.rows (M i).coords.endomorphisms.tests
    ((C i).complementList (main i) (a i) (hl i) (B i))) := by
  let s := fun i => (C i).complementWords (main i) (a i) (hl i) (B i)
  let f := fun i (g : (C i).slotFix (a i)) => u i g.val
  let k := fun i => (s i).length
  have hs := h.complementWords a ha hd nd hw main hl B hB
  have hn := Atom.Probe.count (l := s) (f := f) hs
  have hg := Atom.Probe.entries (l := s) (f := f) hs h.data.degree
  let g := fun z : Σ i, Fin (k i) => (s z.1).get z.2
  have ht := (h.liftFin k).activeLift (fun z => a z.1) (ha.liftFin k) g hg
  exact Elimination.map_rows (l := s) (cs := fun i => (M i).coords.endomorphisms.tests)
    (fun i v => ((C i).activeLift (a i) v).restrictScalars (ZMod (p i))) hn ht

theorem complementKernel : Word Γ (fun i => Elimination.rows (M i).coords.endomorphisms.tests
    ((C i).complementKernel (main i) (a i) (hl i) (B i))) :=
  h.data.productEqualizer (fun i => (C i).complementList (main i) (a i) (hl i) (B i))
    (h.complementList a ha hd nd hw main hl B hB) (fun i => (C i).activeAlgebra (a i))
    (h.activeAlgebra a ha)

theorem complementTest : Num Γ (fun i => bit
    (Partial.projector (M i).coords.endomorphisms
      ((C i).complementKernel (main i) (a i) (hl i) (B i)) ≠ 0)) := by
  let k := fun i => (C i).complementKernel (main i) (a i) (hl i) (B i)
  have hp := h.data.projector k (h.complementKernel a ha hd nd hw main hl B hB)
  have hz := Elimination.zero_row (fun i => (M i).coords.endomorphisms.tests) h.data.endWidth
  exact bit_not (GI.RAM.Quartic.Inspect.equal (fun i => (M i).coords.endomorphisms)
    (fun i => Partial.projector (M i).coords.endomorphisms (k i)) (fun _ => 0) hp hz)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
