module

public import Isomorphism.LogSquared.DigitRAM.Transition

@[expose] public section

/-! # Read the current pairs and emit the exact prime-digit transcript -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace Station
variable (s : Station)
open GI.RAM.ShortRead
open GI.Faithful.Window
open GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear
open GI.RAM.First.Quartic.LabelScheme

open GI.RAM.First.Quartic.Inflation
open GI.RAM.QuarticProjection.Cyclic (pairs)
variable (K : Cyclic.Block)

namespace Read
variable {q : α → Station} (h : Read Γ q)
include h


theorem step (z : ∀ i, (q i).t.Pairs) (ok : ∀ i, answers (z i).answer ⊆ (q i).W)
    (hw : Word Γ (fun i => pairs (q i).t (z i))) :
    Plays Γ (fun i => (q i).log K (z i) (ok i))
      (fun i => pairs (q i).t ((q i).out K (z i) (ok i))) := by
  have ht := Solvable.absent (fun i => (q i).sourcePair) (fun i => (z i).answer) hw
  apply Plays.cases ht
  · apply (Plays.done (Word.bit (Γ.reindex (@Subtype.val α (fun i => (z i).answer = none)))
      false)).congr
    · exact fun i => ((q i.val).misses K (z i.val) (ok i.val) i.property).1.symm
    exact fun i => ((q i.val).misses K (z i.val) (ok i.val) i.property).2.symm
  let e := @Subtype.val α (fun i => ¬(z i).answer = none)
  choose a he using fun i => Option.ne_none_iff_exists'.mp
    (show (z (e i)).answer ≠ none from i.property)
  have ha (i) : (a i).solutions ⊆ (q (e i)).W := by
    have b := ok (e i)
    rw [he] at b
    exact b
  let v := fun i => CompareGraph.typed (a i) (ha i)
  have read : Word (Γ.reindex e) (fun i => Pullback.coset (q (e i)).source (v i)) := by
    apply ((hw.reindex e).drop (Num.const _ 1)).congr
    intro i
    change (Pullback.reply (q (e i)).sourcePair (z (e i)).answer).drop 1 =
      Pullback.coset _ (CompareGraph.typed (a i) (ha i))
    rw [he,numbered]
    rfl
  apply ((h.pull (Δ := Γ.reindex e) e ⟨id,fun _ _ => rfl⟩).exchange v read K).congr
  · exact fun i => ((q (e i)).found K _ (ok (e i)) _ (ha i) (he i)).1.symm
  exact fun i => ((q (e i)).found K _ (ok (e i)) _ (ha i) (he i)).2.symm

end Read

end Station

end GI.LogSquared.DigitRAM
end
