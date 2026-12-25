module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Pivot

@[expose] public section

/-!
# Reading every coordinate on an elementary interval

A prefix computation keeps a single permutation of the original cover
as its state. The final loop tabulates the tests in their given order,
including the zeros forced by dependent generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.Faithful GI.Faithful.Layer
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Context α} {d : α → ℕ} {J : ∀ a, TopBase (d a)}
    {B U : ∀ a, Slice (J a)} [∀ a, (B a).VectorLayer (U a)]
    (hn : Num Γ (fun a => (J a).degree))
    (hp : Num Γ (fun a => (B a).characteristic (U a)))
    (hb : Plan.Given Γ B) (hu : Plan.Given Γ U)
    (g : ∀ a, (J a).cover.group) (hg : Scan.Table Γ (fun a => (J a).cover.group.subtype (g a)))
    (z : ∀ a, Additive ((B a).factor (U a)))
    (hz : ∀ a, (B a).cover.project (g a) = (z a).toMul.val)

set_option maxHeartbeats 600000 in
include hn hp hb hu hz in
theorem advance (i : ∀ a, Fin (U a).handles.length) (hi : Num Γ (fun a => (i a).val))
    (hr : Scan.Table Γ (fun a => (J a).cover.group.subtype
      ((B a).remainderLift (U a) (g a) (z a) (i a).val))) :
    Scan.Table Γ (fun a => (J a).cover.group.subtype
      ((B a).remainderLift (U a) (g a) (z a) ((i a).val+1))) := by
  have hc := pivot hn hb hu i hi hp g z hz hr
  have hx := handle hn hu i hi
  apply Word.congr (hr.mul ((hx.power hn hc).inv hn) hn)
  intro a
  dsimp only
  rw [(B a).remainderLift_step (U a) (g a) (z a) _ (i a).isLt, map_mul, map_inv, map_pow]
  rfl

include hn hp hb hu hg hz

set_option maxHeartbeats 600000 in
theorem remainder {m : α → ℕ} (hm : Num Γ m) (hl : ∀ a, m a ≤ (U a).handles.length) :
    Scan.Table Γ (fun a => (J a).cover.group.subtype
      ((B a).remainderLift (U a) (g a) (z a) (m a))) := by
  let w := fun a k => (Codec.permutation (J a).degree).put ((J a).cover.group.subtype
    ((B a).remainderLift (U a) (g a) (z a) k))
  let Δ := (Γ.bindFin m).adjoin (fun y => w y.1 y.2.val)
  let i := fun y : Σ a, Fin (m a) => (y.2.castLE (hl y.1))
  have hstep : Word Δ (fun y => w y.1 (y.2.val+1)) := by
    refine advance (Γ := Δ) (J := fun y => J y.1) (B := fun y => B y.1) (U := fun y => U y.1)
      (hn.pull Sigma.fst (some ∘ some) (fun _ _ => rfl))
      (hp.pull Sigma.fst (some ∘ some) (fun _ _ => rfl))
      (Word.pull hb Sigma.fst (some ∘ some) (fun _ _ => rfl))
      (Word.pull hu Sigma.fst (some ∘ some) (fun _ _ => rfl))
      (fun y => g y.1) (fun y => z y.1) (fun y => hz y.1)
      i ((Num.finIndex Γ m).pull id some (fun _ _ => rfl)) (Word.input Δ none)
  have b := hn.add (Num.const _ 1)
  exact Word.iterateFin (v := w) hg hm hstep (b.add (hn.mul b))
    (fun _ _ _ => Codec.permutation_length_le _)

set_option maxHeartbeats 600000 in
theorem coordinate (i : ∀ a, Fin (U a).handles.length) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((B a).coordinate (U a) (z a) (i a).val).val) :=
  pivot hn hb hu i hi hp g z hz (remainder hn hp hb hu g hg z hz hi (fun a => (i a).isLt.le))

set_option maxHeartbeats 600000 in
theorem chart :
    Word Γ (fun a => Codec.nat.list.put (((B a).chart (U a)).tests.map fun f => (f (z a)).val)) := by
  let m := fun a => (U a).handles.length
  have h := coordinate (Γ := Γ.bindFin m) (J := fun y => J y.1)
    (B := fun y => B y.1) (U := fun y => U y.1)
    (hn.liftFin m) (hp.liftFin m) (hb.liftFin m) (hu.liftFin m)
    (fun y => g y.1) (hg.liftFin m) (fun y => z y.1) (fun y => hz y.1)
    Sigma.snd (Num.finIndex Γ m)
  have hm := handle_count hu
  let f := fun a i => Codec.nat.put (((B a).coordinate (U a) (z a) i).val)
  have hw := Word.tabulateFin hm (f := fun a i => f a i.val) h.put
  apply (hm.put.append hw).congr
  intro a
  rw [flatMap_range _ (f a)]
  change _ = Codec.nat.put (((B a).chart (U a)).tests.map fun c => (c (z a)).val).length ++
    (((B a).chart (U a)).tests.map fun c => (c (z a)).val).flatMap Codec.nat.put
  simp only [Slice.chart, Slice.coordinates, Suffix.coords, List.length_map, List.length_range,
    List.flatMap_map]
  rfl

end GI.RAM.First.Quartic.Inflation.Solvable
