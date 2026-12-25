module

public import Isomorphism.LogSquared.CoordinateRAM.PointRectangle

@[expose] public section

/-! # Preserve absent replies when constructing the local product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.RAM.QuarticProjection
open GI.LogSquared.Positions.Mixed

namespace PrefixRead

variable {G K : α → Type} [∀ i, Group (G i)] [∀ i, Group (K i)]
    {n : α → ℕ} (U : ∀ i, (G i × K i) →* Perm (n i))
    (s : ∀ i, List (G i)) (w : ∀ i, G i)

theorem rectangle (b : ∀ i, Option (GeneratorCoset (K i))) (hn : Num Γ n)
    (hs : PermList Γ (fun i => (s i).map (leftAct (U i))))
    (hw : Scan.Table Γ (fun i => leftAct (U i) (w i)))
    (hb : Word Γ (fun i => Solvable.reply (rightAct (U i)) (b i))) :
    Word Γ (fun i => Solvable.reply (U i) (Prefix.rectangle (s i) (w i) (b i))) := by
  let R := fun i => rightAct (U i)
  let P := fun i => b i = none
  apply cases_word (P := P) (Solvable.absent R b hb)
  · apply (Word.bit _ false).congr
    intro i
    rw [show b i.val = none from i.property]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  choose c hc using fun i : {i // ¬P i} => Option.ne_none_iff_exists'.mp i.property
  have t : Word (Γ.reindex e) (fun i => Pullback.coset (R (e i)) (c i)) := by
    apply ((Pullback.content R b hn hb).reindex e).congr
    intro i
    exact congrArg (Pullback.coset (R (e i))) (by rw [hc i]; rfl)
  apply (rectangleSome (fun i => U (e i)) (fun i => s (e i)) (fun i => w (e i)) c
    (hn.reindex e) (Word.reindex hs e) (Word.reindex hw e) t).congr
  intro i
  rw [hc i]

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
