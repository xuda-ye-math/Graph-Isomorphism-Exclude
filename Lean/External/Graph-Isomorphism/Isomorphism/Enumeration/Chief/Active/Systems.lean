module

public import Isomorphism.Enumeration.Chief.Active.Products

@[expose] public section

/-!
# Running both projector systems on the ambient coordinates
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra Module

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

variable (L : ∀ a, List (End (ZMod (p a)) (M a).V))
    (hL : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (L a)))

include h hL

theorem productLeft (T : ∀ a, End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a))) :
    Word Γ (fun a => Elimination.row (Partial.leftTests (M a).coords.endomorphisms (L a)) (T a)) :=
  (h.probeLeft L hL T ht).congr fun a =>
    (ProductProbes.leftRow (M a).coords.endomorphisms (L a) (T a)).symm

theorem productRight (T : ∀ a, End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a))) :
    Word Γ (fun a => Elimination.row (Partial.rightTests (M a).coords.endomorphisms (L a)) (T a)) :=
  (h.probeRight L hL T ht).congr fun a =>
    (ProductProbes.rightRow (M a).coords.endomorphisms (L a) (T a)).symm

set_option maxHeartbeats 560000 in
theorem projector :
    Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests
      (Partial.projector (M a).coords.endomorphisms (L a))) := by
  let cs := fun a => Partial.leftTests (M a).coords.endomorphisms (L a)
  let ds := fun a => (M a).coords.endomorphisms.tests
  let k := fun a => (L a).length
  have hc : Num Γ (fun a => (cs a).length) := ((Elimination.count hL).mul h.endWidth).congr
    fun a => (ProductProbes.leftLength (M a).coords.endomorphisms (L a)).symm
  have hv : Word Γ (fun a => Elimination.rows (cs a) (L a)) := by
    have hw := (h.liftFin k).productLeft (fun z => L z.1) (hL.liftFin k)
      (fun z => (L z.1).get z.2) (Elimination.all_rows (cs := ds) (xs := L) h.endWidth hL)
    have hm := Elimination.map_rows (I := fun a => End (ZMod (p a)) (M a).V)
      (l := L) (cs := cs) (fun _ => id) (Elimination.count hL) hw
    exact hm.congr fun _ => by rw [List.map_id]
  exact Elimination.partialSolution L ds cs (fun _ => 1)
    h.prime h.endWidth hc hL hv (h.productLeft L hL (fun _ => 1) h.endOne)

set_option maxHeartbeats 560000 in
theorem productEqualizer (b : ∀ a, List (End (ZMod (p a)) (M a).V))
    (hb : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (b a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      (Partial.equalizer (M a).coords.endomorphisms (b a) (L a))) := by
  let cs := fun a => Partial.rightTests (M a).coords.endomorphisms (L a)
  let ds := fun a => (M a).coords.endomorphisms.tests
  let k := fun a => (b a).length
  have hn := Elimination.count hL
  have hc : Num Γ (fun a => (cs a).length) := (hn.mul (hn.mul h.endWidth)).congr
    fun a => (ProductProbes.rightLength (M a).coords.endomorphisms (L a)).symm
  have hv : Word Γ (fun a => Elimination.rows (cs a) (b a)) := by
    have hw := (h.liftFin k).productRight (fun z => L z.1) (hL.liftFin k)
      (fun z => (b z.1).get z.2) (Elimination.all_rows (cs := ds) (xs := b) h.endWidth hb)
    have hm := Elimination.map_rows (I := fun a => End (ZMod (p a)) (M a).V)
      (l := b) (cs := cs) (fun _ => id) (Elimination.count hb) hw
    exact hm.congr fun _ => by rw [List.map_id]
  exact Elimination.kernel_with cs ds b h.prime hc h.endWidth hv hb

end GI.RAM.First.Quartic.Inflation.Affine.Data

end
