module

public import Isomorphism.LogSquared.LocalRAM.RegularMark

@[expose] public section

/-!
# Deciding whether a mark belongs to the restricted alphabet

Test regularity at the common anchor. In the regular case the
selected singleton determines the orbit that is retained. The
natural case never reads an index in the regular table.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {x : α → Row}

open GI.Quartic.OrdinaryRAM.Regular

def TagIndex : Prop :=
  ∀ {β : Type} {Δ : Context β} {d : β → ℕ} {j : ∀ i, Internal (d i)}
    (F : ∀ i, Frame (j i)) (a : ∀ i, (F i).Axis),
    RowMarks.Catalogue.Display Δ (fun i => RowMarks.catalogue (F i) (a i)) →
    ∀ hs : ∀ i, GI.Height.letters ((F i).Atom (a i)) < 9,
    Num Δ (fun i => (((F i).alphabet (a i)).lookup {Marks.tag (F i) (a i) (hs i)}
      ((((F i).alphabet (a i)).small (hs i) _).mpr ⟨_,rfl⟩)).val)

namespace Visible

variable (v : Visible Γ x) (main : GI.CFSG) (scale : Num Γ (fun i => (Scales.mk (x i).u.d).P))
    (tag : TagIndex)

include v main scale tag

theorem seed (b : Bool) (a : ∀ i, (x i).u.F.Active b)
    (ha : Num Γ (fun i => ((x i).u.F.positionNumber b (a i)).val))
    (hs : ∀ i, GI.Height.letters ((x i).u.F.Atom (a i).val) < 9) :
    Num Γ (fun i => ((x i).u.F.markNumber b (Marks.seed (x i).u.F b (a i) (hs i))).val) :=
  (v.sizes main scale b).index (fun i => Marks.seed (x i).u.F b (a i) (hs i)) ha
    (tag (fun i => (x i).u.F) (fun i => (a i).val) (v.display main scale b a ha) hs)

theorem keep (b : Bool) (p : ∀ i, (x i).u.F.Mark b)
    (hp : Num Γ (fun i => ((x i).u.F.markNumber b (p i)).val)) :
    Num Γ (fun i => bit (Marks.Keep (x i).u.F b (p i))) := by
  let a := fun i => Marks.anchor (x i).u.F b (p i).1
  have pos := (v.sizes main scale b).parent (fun i => (x i).u.F.markNumber b (p i)) hp
  simp only [Equiv.symm_apply_apply] at pos
  have ha := v.anchor b (fun i => (p i).1) pos
  let small := fun i => GI.Height.letters ((x i).u.F.Atom (a i).val) < 9
  unfold Formula.Num
  apply cases_word (P := small) (v.regular main scale b a ha)
  · let f := @Subtype.val α small
    let w := v.reindex f
    have hz := w.seed main (scale.reindex f) tag b (fun i => a (f i))
      (ha.reindex f) (fun i => i.property)
    have h := w.same main (scale.reindex f) b
      (fun i => Marks.seed (x (f i)).u.F b (a (f i)) i.property) (fun i => p (f i))
      hz (hp.reindex f)
    refine (h.congr ?_).ones
    intro i
    exact congrArg bit (propext ⟨fun r _ => r,fun r => r i.property⟩)
  · refine ((Num.const _ 1).congr ?_).ones
    intro i
    exact (bit_true (fun hs => (i.property hs).elim)).symm

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
