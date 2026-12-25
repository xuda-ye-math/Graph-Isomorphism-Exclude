module

public import GIMachine.Quartic.Affine.Spectral.Slot
public import GIMachine.Quartic.Affine.Spectral.Reduced
public import GIMachine.Quartic.Affine.Spectral.Split

@[expose] public section

/-!
# Specializing the ordered split to the chief section

The slot order is the list in the lift computation. Its Cartesian
square therefore supplies exactly the two matrices required by each
spectral generator.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

open GI.Vector.Coordinates.Decompose.Effective
open scoped IsMulCommutative

open GI.Vector.Affine
open scoped Classical

abbrev problem {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} [Nontrivial N.V] (C : N.Chief)
    (j : C.otherSlots) (ha : 2 ≤ C.nativeDim j.val) : Problem where
  p := p
  F := N.powerBase.K
  k := N.scalarDegree
  b := C.scalarBasis
  R := Four N.ambientIndex
  rs := fourRows N.ambientRows
  ord := N.ambientRows_spec.prod.prod
  I := C.quotientSlot j.val × C.quotientSlot j.val
  xs := C.pairsOfSlots j
  M := C.profiles j ha
  span := (C.split_spec j ha).choose
  comm := (C.split_spec j ha).choose_spec.choose
  reduced := profiles_reduced C j ha

end GI.RAM.Quartic.Spectral

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra Image
open GI.Vector.Coordinates.Decompose.Effective GI.RAM.Quartic.Spectral

variable {α : Type} {Γ : Context α} {m : α → ℕ}
variable {p d : α → ℕ} [∀ a, Fact (p a).Prime] {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a)) (C : ∀ a, (M a).Chief)
    (j : ∀ a, (C a).otherSlots) (ha : ∀ a, 2 ≤ (C a).nativeDim (j a).val)
    (lo : PermList Γ (fun a => ((C a).lower (j a).val).gens.map (u a)))
    (hi : PermList Γ (fun a => ((C a).upper (j a).val).gens.map (u a)))

include h v lo hi ha

theorem profileMatrix {l : ∀ a, (C a).quotientSlot (j a).val × (C a).quotientSlot (j a).val}
    (hl : At Γ (fun a => (C a).pairsOfSlots (j a)) l) :
    Spectral.Table Γ (fun a => (C a).scalarBasis) (fun a => fourRows (M a).ambientRows)
      (fun a => (C a).profiles (j a) (ha a) (l a)) := by
  let r := fun a => Nat.minFac ((C a).nativeDim (j a).val ^ 2)
  have : ∀ a, Fact (r a).Prime := fun a => ⟨((C a).section_exponent (j a) (ha a)).1⟩
  let d := fun a => (C a).slotOrder (j a).val
  obtain ⟨lw,up⟩ := At.parts (xs := d) (ys := d) hl (h.orderLength v C j ha lo hi)
  exact Spectral.Table.family (r := r) (h.scalarBasis C) (h.ambientLength C)
    (fun a => (M a).ambientRows_spec) (h.sectionPrime v C j ha lo hi)
    (fun a => (C a).slotMatrix (j a).val (ha a)) l
    (h.liftMatrix v C j ha lo hi lw) (h.liftMatrix v C j ha lo hi up)

variable [∀ a, Nontrivial (M a).V]

theorem spectralInput : Spectral.Input Γ (fun a => problem (C a) (j a) (ha a)) := by
  have n := h.orderLength v C j ha lo hi
  refine ⟨h.scalarBasis C,fourthLength (h.ambientLength C),productLength n n,?_⟩
  intro β Δ e inc l hl
  exact (h.pull e inc.port inc.value).profileMatrix (fun z => v (e z)) (fun z => C (e z))
    (fun z => j (e z)) (fun z => ha (e z)) (Word.weaken lo inc) (Word.weaken hi inc)
    (l := l) hl

theorem planeLength : Num Γ (fun a => ((C a).planeRows (j a) (ha a)).length) :=
  (h.lineCount v C j lo hi).congr fun a => (C a).planeRows_length (j a) (ha a)

theorem planeMatrix {i : ∀ a, Fin ((C a).planeRows (j a) (ha a)).length}
    (hi' : Num Γ (fun a => (i a).val)) :
    Spectral.Table Γ (fun a => (C a).scalarBasis) (fun a => fourRows (M a).ambientRows)
      (fun a => ((C a).planeRows (j a) (ha a)).get (i a)) :=
  (h.spectralInput v C j ha lo hi).projector (j := i) hi'

end GI.RAM.First.Quartic.Inflation.Affine.Data

