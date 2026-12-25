module

public import Isomorphism.LogSquared.CoordinateRAM.SliceEntry
public import GIReduce.LogSquared.Coordinates.SlotColumn
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Lift

@[expose] public section

/-! # The slot frame is readable directly in the chief-layer data -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.First.Quartic.Inflation.Affine
open scoped _root_.Classical

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination


include h ha

theorem slotImages :
    Word Γ (fun i => Elimination.rows (M i).coords.endomorphisms.tests
      ((Coordinates.fromBasis (SlotFrame.frame (C i) (a i))).gens.map
        (SlotFrame.rep (C i) (a i)))) := by
  apply (Elimination.echelon (fun i => (M i).coords.endomorphisms.tests)
    (fun i => (C i).activeAlgebra (a i)) h.data.prime h.data.endWidth (h.activeAlgebra a ha)).congr
  intro i
  exact congrArg (Elimination.rows (M i).coords.endomorphisms.tests)
    (SlotFrame.images _ (SlotFrame.faithful (C i) (a i)) _ _ (SlotFrame.range (C i) (a i))).symm

theorem slotSize :
    Num Γ (fun i => (SlotFrame.reduced (M i).coords.endomorphisms
      ((C i).activeAlgebra (a i))).length) :=
  (Elimination.count (slotImages h a ha)).congr fun _ => by
    simp only [Coordinates.fromBasis,List.length_map,List.length_finRange]

theorem slotPush (v : ∀ i, SlotFrame.RingAt (C i) (a i))
    (hv : Word Γ (fun i => row (Coordinates.fromBasis (SlotFrame.frame (C i) (a i))).tests (v i))) :
    Word Γ (fun i => row (M i).coords.endomorphisms.tests
      (SlotFrame.rep (C i) (a i) (v i))) :=
  Nonunit.push _ _ _ h.data.prime h.data.endWidth (slotSize h a ha) (slotImages h a ha) v hv

theorem slotPull (v : ∀ i, SlotFrame.RingAt (C i) (a i))
    (hv : Word Γ (fun i => row (M i).coords.endomorphisms.tests
      (SlotFrame.rep (C i) (a i) (v i)))) :
    Word Γ (fun i => row (Coordinates.fromBasis (SlotFrame.frame (C i) (a i))).tests (v i)) :=
  Nonunit.pull _ _ _ h.data.prime h.data.endWidth (slotSize h a ha) (slotImages h a ha)
    (fun i => SlotFrame.faithful (C i) (a i)) v hv

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
