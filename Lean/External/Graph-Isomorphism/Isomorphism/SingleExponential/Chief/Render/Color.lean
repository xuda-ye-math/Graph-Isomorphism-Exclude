module

public import Isomorphism.SingleExponential.Chief.Render.Cases
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.ColorCode

@[expose] public section

/-!
# Color and motion of a numbered position
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

variable (h : Parsed Γ z r) (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
include h hu

theorem moveSmall (b : ∀ i, ((z i).atom (r i)).Small)
    (hb : Active Γ z (fun i => (b i).val)) :
    Sites Γ z r (fun i => ((z i).atom (r i)).outer (u i) (.inl (b i))) := by
  have v := h.shown.layers.activePerm _ hb (fun i => (u i).val.val) hu
  exact h.siteSmall (fun i => ((z i).atom (r i)).split.moving (u i).val (b i)) v

theorem moveLetter (j : ∀ i, ((z i).atom (r i)).Big)
    (t : ∀ i, RetainedLetters (((z i).atom (r i)).labels (j i)))
    (hj : Active Γ z (fun i => (j i).val)) (ht : Num Γ (fun i => (t i).2.val.val)) :
    Sites Γ z r (fun i => ((z i).atom (r i)).outer (u i)
      (((z i).atom (r i)).letter (j i) (t i))) := by
  let v := fun i => (z i).atom (r i)
  let y := fun i => (⟨(t i).1,((v i).factors (u i) (j i) (t i).1).val (t i).2⟩ :
    RetainedLetters ((v i).labels (j i)))
  have p := h.natural (fun i => (j i).val) hj (fun i => (v i).compressed (j i))
    (fun i => (v i).bigFix (u i) (j i)) hu
  have hy : Num Γ (fun i => (y i).2.val.val) :=
    (p.apply (j := fun i => (t i).2.val) ht).congr fun i =>
      congrArg Fin.val ((v i).letter_value (u i) (j i) (t i).1 (t i).2).symm
  exact h.site (fun i => (v i).letter (j i) (y i)) hj (hy.add (Num.const _ 1))

end Parsed

namespace Parsed

variable (h : Parsed Γ z r) (a : ∀ i, ((z i).atom (r i)).Address)
    (ha : Sites Γ z r a)
include h ha

theorem isLetter : Num Γ (fun i => bit (((z i).atom (r i)).letterColor
    (((z i).atom (r i)).table.color (a i)))) :=
  (bit_not (bit_isZero (h.offsetOf ha))).congr fun i =>
    congrArg bit (propext (((z i).atom (r i)).letter_iff (a i)).symm)

theorem colorBit (k : Fin 4) :
    Num Γ (fun i => bit (((z i).atom (r i)).colorBit (a i) k = true)) := by
  obtain ⟨P,hp,⟨u,_,eu⟩,⟨j,t,hj,ht,et⟩⟩ := h.splitSites a ha
  apply cases_word hp
  · apply (Num.const _ 0).ones.congr
    intro i
    dsimp only
    rw [show a i.val = _ from congrFun eu i]
    exact congrArg ones (bit_false Bool.false_ne_true).symm
  let e := @Subtype.val α (fun i => ¬ P i)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have sets := h.table inc (fun i => (j i).val) hj
    (fun i => ((z (e i)).atom (r (e i))).compressed (j i))
  apply ((sets.sets k).mem (fun i => (t i).2.val) ht).ones.congr
  intro i
  dsimp only
  rw [show a i.val = _ from congrFun et i]
  exact congrArg ones (congrArg bit (propext
    (((z i.val).atom (r i.val)).pattern_eq (j i) (t i) k)))

variable (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
include s

theorem anchorColor :
    Active Γ z (fun i => ((z i).atom (r i)).colorSlot (a i)) := by
  obtain ⟨P,hp,⟨u,hu,eu⟩,⟨j,_,hj,_,et⟩⟩ := h.splitSites a ha
  apply casesAt hp
  · let e := @Subtype.val α P
    have hs := ((h.reindex e).transports (s.reindex e) u hu).1
    apply Spectral.At.congr hs
    intro i
    rw [show a i.val = _ from congrFun eu i]
    rfl
  apply Spectral.At.congr hj
  intro i
  rw [show a i.val = _ from congrFun et i]
  rfl

end Parsed

private theorem casesImage {X : α → Type} {P : α → Prop}
    {l : ∀ i, List (X i)} {a : ∀ i, X i}
    (v : ∀ i, X i → X i) (hp : Num Γ (fun i => bit (P i)))
    {b : ∀ i : Subtype P, X i.val} {c : ∀ i : {i // ¬ P i}, X i.val}
    (eb : (fun i : Subtype P => a i.val) = b)
    (ec : (fun i : {i // ¬ P i} => a i.val) = c)
    (yes : Spectral.At (Γ.reindex (@Subtype.val α P)) (fun i => l i.val)
      (fun i => v i.val (b i)))
    (no : Spectral.At (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun i => l i.val)
      (fun i => v i.val (c i))) :
    Spectral.At Γ l (fun i => v i (a i)) := by
  subst b c
  exact casesAt hp yes no

namespace Parsed

variable (h : Parsed Γ z r)
include h

theorem sameColor
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (a b : ∀ i, ((z i).atom (r i)).Address)
    (ha : Sites Γ z r a) (hb : Sites Γ z r b) :
    Num Γ (fun i => bit (((z i).atom (r i)).table.color (a i) =
      ((z i).atom (r i)).table.color (b i))) := by
  have first := Active.equal (h.anchorColor a ha s) (h.anchorColor b hb s)
  have rest := Atoms.allConstants (Γ := Γ) (X := Fin 4) (p := fun i k =>
    ((z i).atom (r i)).colorBit (a i) k = true ↔ ((z i).atom (r i)).colorBit (b i) k = true)
    (fun k => Atoms.iffBit (h.colorBit a ha k) (h.colorBit b hb k))
  exact (bit_and first rest).congr fun i =>
    congrArg bit (propext (((z i).atom (r i)).color_iff (a i) (b i)).symm)

attribute [local irreducible] Frame.Chief.AtomRow.outer

private theorem moveLeft (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
    {P : α → Prop} (b : ∀ i : Subtype P, ((z i.val).atom (r i.val)).Small)
    (hb : Active (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => (b i).val)) :
    Sites (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => r i.val)
      (fun i => ((z i.val).atom (r i.val)).outer (u i.val) (Sum.inl (b i))) :=
  (h.reindex (@Subtype.val α P)).moveSmall (fun i => u i.val)
    (hu.reindex (@Subtype.val α P)) b hb

private theorem moveRight (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
    {P : α → Prop} (j : ∀ i : Subtype P, ((z i.val).atom (r i.val)).Big)
    (t : ∀ i : Subtype P, RetainedLetters (((z i.val).atom (r i.val)).labels (j i)))
    (hj : Active (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => (j i).val))
    (ht : Num (Γ.reindex (@Subtype.val α P)) (fun i => (t i).2.val.val)) :
    Sites (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => r i.val)
      (fun i => ((z i.val).atom (r i.val)).outer (u i.val)
        (((z i.val).atom (r i.val)).letter (j i) (t i))) :=
  (h.reindex (@Subtype.val α P)).moveLetter (fun i => u i.val)
    (hu.reindex (@Subtype.val α P)) j t hj ht

theorem moved (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
    (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    Sites Γ z r (fun i => ((z i).atom (r i)).outer (u i) (a i)) := by
  obtain ⟨P,hp,⟨b,hb,eb⟩,⟨j,t,hj,ht,et⟩⟩ := h.splitSites a ha
  exact casesImage (a := a) (l := fun i => ((z i).atom (r i)).positions)
    (fun i => ((z i).atom (r i)).outer (u i)) hp eb et
    (h.moveLeft u hu b hb) (h.moveRight u hu j t hj ht)

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
