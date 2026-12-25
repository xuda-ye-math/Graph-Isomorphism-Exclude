module

public import Isomorphism.LogSquared.MatchRAM.Tails

@[expose] public section

/-! # The complete candidate list in model order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a b : α → Deck} {x y : ∀ i, (a i).G} {l : ∀ i, List (a i).G}

variable {s : ∀ i, List (List (a i).G)}

theorem Blocks.count (h : Blocks Γ a s) : Num Γ (fun i => (s i).length) :=
  Archive.Visible.count (l := s) (f := fun i => (a i).block) h

theorem Blocks.entries (h : Blocks Γ a s) :
    Items (Γ.bindFin fun i => (s i).length) (fun z => a z.1) (fun z => (s z.1).get z.2) :=
  Archive.Visible.entries (l := s) (f := fun i => (a i).block) h

theorem prepend (h : Items Γ a l) (v : Blocks Γ a s) :
    Blocks Γ a (fun i => (s i).map (l i ++ ·)) := by
  apply Archive.map s (fun i => (l i ++ ·)) v.count
  apply Word.congr (PermList.append (h.lift (fun i => (s i).length)) v.entries)
  intro i
  simp only [Deck.block,List.map_append]

theorem combinations (w : Ready Γ a) (h : Mark Γ a x) :
    Blocks Γ a (fun i => (Models.heads (a i).rows).flatMap fun r =>
      (Models.tails (a i).rows (x i)).map (r ++ ·)) := by
  let u := fun i => Models.heads (a i).rows
  let n := fun i => (u i).length
  apply Archive.flatMap u (fun i r => (Models.tails (a i).rows (x i)).map (r ++ ·))
    (heads w).count
  exact prepend (heads w).entries (tails (w.lift n) (h.lift n))

theorem candidates (w : Ready Γ a) :
    Blocks Γ a (fun i => Models.candidates (a i).rows) := by
  apply Archive.flatMap (fun i => (a i).rows)
    (fun i t => (Models.heads (a i).rows).flatMap fun r =>
      (Models.tails (a i).rows t).map (r ++ ·)) w.rows.count
  exact combinations (w.lift (fun i => (a i).rows.length)) (w.rows.entries w)

end GI.LogSquared.Wide.Wire.MatchPlay
end
