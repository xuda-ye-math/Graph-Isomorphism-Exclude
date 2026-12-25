module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Generators
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Filter

@[expose] public section

/-!
# The ordered positions of one color

Filtering is performed on ranks in the original position order,
retaining every occurrence selected by the presentation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

def tag (x : Cell) (z : x.X) := Codec.nat.put (pos x z).val ++ []

abbrev fiber (x : Cell) (z : x.X) :=
  x.Y.listedFiber (x.Y.color z) x.D.positions

abbrev label (x : Cell) (z : x.X) (a : line x z) := tag x a.val

private theorem filter (x : Cell) (z : x.X) :
    (fiber x z).map (label x z) =
      (x.D.positions.filter fun a => decide (x.Y.color a = x.Y.color z)).map (tag x) := by
  unfold fiber label Layout.listedFiber
  rw [List.map_pmap,List.pmap_eq_map]

abbrev Fiber (Γ : Formula.Context α) (x : α → Cell) (z : ∀ i, (x i).X) :=
  Archive.Visible Γ (fun i => label (x i) (z i)) (fun i => fiber (x i) (z i))

theorem Access.readFiber (h : Access Γ x) (z : ∀ i, (x i).X) (hz : Site Γ x z) :
    Fiber Γ x z := by
  have rows := @Archive.visible α Γ (fun i => (x i).X) (fun i => tag (x i))
    (fun i => (x i).D.positions) h.count
    ((site.mp (allSites (x := x) (Γ := Γ))).put.append (Word.const _ []))
  have eq := h.same (under Γ fun i => (x i).D.positions.length)
    (fun i => (x i.1).D.positions.get i.2) (fun i => z i.1)
    (allSites (x := x)) (hz.liftFin _)
  have ls := rows.filter (fun i a => decide ((x i).Y.color a = (x i).Y.color (z i)))
    (eq.congr fun _ => by rw [decide_eq_true_eq])
  exact Archive.Records.congr ls fun _ => (filter _ _).symm

variable {z : ∀ i, (x i).X}

theorem Fiber.count (h : Fiber Γ x z) : Num Γ (fun i => (fiber (x i) (z i)).length) :=
  @Archive.Visible.count α Γ (fun i => line (x i) (z i)) (fun i => label (x i) (z i))
    (fun i => fiber (x i) (z i)) h

theorem Fiber.sites (h : Fiber Γ x z) :
    Site (Γ.bindFin fun i => (fiber (x i) (z i)).length)
      (fun i => x i.1) (fun i => ((fiber (x i.1) (z i.1)).get i.2).val) := by
  have t := @Archive.Visible.entries α Γ (fun i => line (x i) (z i))
    (fun i => label (x i) (z i)) (fun i => fiber (x i) (z i)) h
  exact site.mpr (t.headField.congr fun _ => field_zero _ _)

theorem Fiber.lift (h : Fiber Γ x z) (n : α → ℕ) :
    Fiber (Γ.bindFin n) (fun i => x i.1) (fun i => z i.1) :=
  @Archive.Visible.liftFin α Γ (fun i => line (x i) (z i)) (fun i => label (x i) (z i))
    (fun i => fiber (x i) (z i)) h n

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
