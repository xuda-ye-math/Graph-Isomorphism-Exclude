module

public import Isomorphism.LogSquared.MarkedRAM.Second

@[expose] public section

/-! # Reading the aligned rows and making at most one marked call -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide

open Layers

private theorem present {α : Type} {Γ : Formula.Context α} {G : α → Type}
    [∀ i, Group (G i)] {m : α → ℕ} (u : ∀ i, G i →* Perm (m i))
    (t : ∀ i, Option (GeneratorCoset (G i))) (v : ∀ i, GeneratorCoset (G i))
    (hv : ∀ i, t i = some (v i)) (hm : Num Γ m)
    (ht : Word Γ (fun i => Solvable.reply (u i) (t i))) :
    Word Γ (fun i => ShortRead.Pullback.coset (u i) (v i)) := by
  apply Word.congr (ShortRead.Pullback.content u t hm ht)
  intro i
  rw [hv]
  rfl

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Scale Γ u)
include hw

variable (M : Word Γ (fun i => (u i).rowMatrix))
    (V : Word Γ (fun i => (u i).topAnswer))

include M V

theorem offered :
    Word Γ (fun i => Solvable.reply (u i).Cover.subtype (u i).offered) :=
  h.allowed hw M V

variable (f : ∀ i, (u i).ChartAnswer)

theorem play_present (v : ∀ i, (u i).ChartCoset)
    (hv : ∀ i, (u i).offered = some (v i)) :
    Plays Γ (fun i => (u i).lastLog (f i)) (fun i => (u i).lastWord (f i)) := by
  have hc := present (fun i => (u i).Cover.subtype) (fun i => (u i).offered)
    v hv (h.chartDegree hw) (h.offered hw M V)
  let r := fun i => (u i).normalized (v i)
  let c := f
  have q : Word Γ (fun i => (u i).chartAsk (r i)) :=
    (Word.bit Γ true).append ((Word.bit Γ true).append
      ((Word.bit Γ false).append ((Word.bit Γ true).append
        ((Word.bit Γ false).append (h.preliminary hw v hc)))))
  have raw := Plays.ask q (fun i => Jobs.response (u i).Cover.subtype (c i))
  refine Plays.congr (Plays.finish raw (v := fun i => Jobs.vectorReply (u i).N
    ((u i).recovered (v i) (c i))) ?_) (fun i => ((u i).lastLog_some (f i) (v i) (hv i)).symm)
    (fun i => ((u i).lastWord_some (f i) (v i) (hv i)).symm)
  intro β e hr
  exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).recovered (hw.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl))
    (fun j => v (e j)) (hc.reindex e) (fun j => c (e j)) hr

theorem play_second :
    Plays Γ (fun i => (u i).lastLog (f i)) (fun i => (u i).lastWord (f i)) := by
  let z := fun i => (u i).offered
  have test := emptyBit (z := z) (fun i => Solvable.reply (u i).Cover.subtype)
    (h.offered hw M V) (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option test
  · intro β e hv
    exact (Plays.done (Word.bit (Γ.reindex e) false)).congr
      (fun i => ((u (e i)).lastLog_none (f (e i)) (hv i)).symm)
      (fun i => ((u (e i)).lastWord_none (f (e i)) (hv i)).symm)
  · intro β e v hv
    exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).play_present
      (hw.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)) (M.reindex e) (V.reindex e) (fun i => f (e i)) v hv

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart
end
