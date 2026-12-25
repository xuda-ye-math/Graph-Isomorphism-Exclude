module

public import Isomorphism.LogSquared.CoordinateRAM.RowCombine

@[expose] public section

/-! # Test for inner automorphisms by lifting the complete ordered quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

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

variable (main : ∀ _ : α, GI.CFSG)
    (hp : Num Γ (fun i => (Scales.mk (d i)).P))
    (plain : ∀ i, ¬compress (C i) (a i))

open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Coordinates


variable [∀ i, Nontrivial (M i).V]
variable (g : ∀ i, (C i).slotFix (a i))
    (hg : Scan.Table Γ (fun i => u i (g i).val))

include h ha hg

theorem trivialAut :
    Num Γ (fun i => bit (((C i).movingAut (a i)).rangeRestrict (g i) = 1)) := by
  have one : Scan.Table Γ (fun i => u i (1 : (C i).slotFix (a i)).val) :=
    Word.congr (Scan.Table.identity h.data.degree) fun i =>
      congrArg (Codec.permutation _).put (map_one (u i)).symm
  apply (sameAut h a ha g (fun _ => 1) hg one).congr
  intro i
  exact congrArg bit (propext ((agrees_iff (C i) (a i) _ (g i)).trans
    (by rw [map_one])))

theorem innerTest {k : α → ℕ} (f : ∀ i, (C i).movingType (a i) →* Perm (k i))
    (inj : ∀ i, Function.Injective (f i)) (hk : Num Γ k)
    (hf : PermList Γ (fun i => (generators (C i) (a i)).map (f i)))
    (t : ∀ i, (C i).movingType (a i)) (ht : Scan.Table Γ (fun i => f i (t i))) :
    Num Γ (fun i => bit (innerAction ((C i).movingAut_full (a i)) (t i) =
      ((C i).movingAut (a i)).rangeRestrict (g i))) := by
  obtain ⟨r,hr,eq⟩ := upperRepresentative h a ha f inj hk hf t ht
  apply (sameAut h a ha r g hr hg).congr
  intro i
  apply congrArg bit
  apply propext
  rw [agrees_iff,eq i]

include main hp plain in
theorem innerMember :
    Num Γ (fun i => bit (((C i).movingAut (a i)).rangeRestrict (g i) ∈
      LocalBudget.inners _ ((C i).movingAut_full (a i)))) := by
  obtain ⟨hc,k,f,hk,inj,hf⟩ := smallView h a ha main hp plain
  let _ : ∀ i, DecidableEq ((C i).movingType (a i)) := fun i => (C i).factorEq (a i)
  let l := fun i => (table (C i) (a i)).rows
  let n := fun i => (l i).length
  have rows : PermList Γ (fun i => (l i).map (f i)) :=
    QuarticProjection.enumerate f inj hk hc (fun i => ((C i).moving_card (a i)).le)
      (fun i => generators (C i) (a i)) hf
  have hn := Atom.Probe.count (l := l) (f := fun i => ⇑(f i)) rows
  have ht := Atom.Probe.entries (l := l) (f := fun i => ⇑(f i)) rows hk
  have each := innerTest (h.liftFin n) (fun z => a z.1) (ha.liftFin n)
    (fun z => g z.1) (Word.liftFin hg n) (fun z => f z.1) (fun z => inj z.1)
    (hk.liftFin n) (Word.liftFin hf n) (fun z => (l z.1).get z.2) ht
  let q := fun i (j : Fin (n i)) =>
    innerAction ((C i).movingAut_full (a i)) ((l i).get j) =
      ((C i).movingAut (a i)).rangeRestrict (g i)
  apply (bit_exists (q := q) hn each).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨(l i).get j,hj⟩
  rintro ⟨t,he⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((table (C i) (a i)).all t)
  exact ⟨j,he⟩

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
