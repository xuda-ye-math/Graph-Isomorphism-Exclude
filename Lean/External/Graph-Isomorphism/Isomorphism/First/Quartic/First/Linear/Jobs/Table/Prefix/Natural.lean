module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Recognize
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Numbered

@[expose] public section

/-!
# Rendering large alternating factors on the recognized letters

The finder used by the priced implementation returns the same first
witness as the physical search. Recognition, masking and scoring
therefore use a single letter order on both copies.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Direct GI.RAM.First.Direct.Coordinate
open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Joint

namespace Recognition

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {a : ℕ}
    (u : ∀ i, Section (d i) (s i) (H i)) (w : ∀ i, (u i).Seed)
    (hd : ∀ i, 5 ≤ d i) (bound : ∀ i, Simple.ExceptionalOrder.{0} (d i) a)
    (hl : ∀ i, ¬ (w i).order ≤ (Scales.mk (d i)).P ^ Simple.sparseExponent a 0)

theorem letterWire {m k : α → ℕ} (hw : ∀ i, (u i).Wide (m i) (k i))
    (g : Given Γ u) (t : Seeded Γ u w) (dd : Num Γ d) :
    Word Γ (fun i => wire (u i)
      ((natural (w i) (hd i) (bound i) (hl i)).column (hd i) (hw i)).labels 2) := by
  let n := fun i => natural (w i) (hd i) (bound i) (hl i)
  let c := fun i => (n i).column (hd i) (hw i)
  have ready := prepare u w hd bound hl g t dd
  have hv : Num Γ (fun i => (n i).v) := ready.count
  have hm := t.count
  have hn := hm.mul hv
  have act : Coordinate.Action Γ u (fun i => (c i).points) :=
    Coordinate.action (u := u) (w := w) (b := fun i => (n i).v)
      (f := fun i => letterRule (w i) (hd i) (bound i) (hl i)) g t hv
      (readable_letters u w hd bound hl ready) (fun i => (c i).points)
      (fun i => realizes_letters (w i) (hd i) (bound i) (hl i) (hw i))
  have cols := Coordinate.columns (u := u) g c (extensionColumns g) hn act
  exact render (u := u) (b := fun i => (n i).v) g c 2 hn hm hv
    (fun _ _ => rfl) (mask u w hd bound hl g t ready) cols

end Recognition

open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (labels proofWide)

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

theorem Scene.letters_eq (x : Scene r a) (h : ¬ IsMulCommutative x.factor.U) (hl : ¬ x.Small h) :
    x.chosen h = ((natural (x.seed h) x.hd x.aut.order hl).column x.hd
      (proofWide x.y x.factor h)).labels := by
  unfold chosen labels OrderLocator.locate
  simp only [Section.Seed.identifyOrder,dite_eq_right hl]
  rfl

namespace Visible

variable (v : Visible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)

include v

theorem letters (hl : ∀ i, ¬ (z i).Small (h i)) :
    Word Γ (fun i => (z i).report (h i)) := by
  have g := v.sectionData h
  apply Word.congr (Recognition.letterWire (fun i => (z i).joint (h i))
    (fun i => (z i).seed (h i)) (fun i => (z i).hd) (fun i => (z i).aut.order)
    hl (fun i => proofWide (z i).y (z i).factor (h i)) g (selected g) v.degree)
  intro i
  rw [Scene.report,Scene.letters_eq _ _ (hl i)]
  rfl

theorem report : Word Γ (fun i => (z i).report (h i)) := by
  apply Image.cases_word (v.small h)
  · let e := @Subtype.val α (fun i => (z i).Small (h i))
    exact (v.reindex e).numbered (fun i => h (e i)) Subtype.property
  · let e := @Subtype.val α (fun i => ¬ (z i).Small (h i))
    exact (v.reindex e).letters (fun i => h (e i)) Subtype.property

end Visible
end GI.Quartic.TableRAM.Primitive

