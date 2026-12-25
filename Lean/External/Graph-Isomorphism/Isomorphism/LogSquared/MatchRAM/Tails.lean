module

public import Isomorphism.LogSquared.MatchRAM.Heads

@[expose] public section

/-! # The guard runs before expansion of a long conjugate tuple -/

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

variable {m : α → ℕ}

theorem Ready.reindex {β : Type} (w : Ready Γ a) (e : β → α) :
    Ready (Γ.reindex e) (fun i => a (e i)) :=
  ⟨w.size.reindex e,Word.reindex w.rows e⟩

theorem restricted (w : Ready Γ a) (h : Items Γ a l) (hm : Num Γ m)
    (pos : ∀ i, 0 < (l i).length) :
    Blocks Γ a (fun i => if (l i).length ^ m i ≤ (a i).rows.length ^ 64
      then lists (l i) (m i) else []) := by
  let P := fun i => (l i).length ^ m i ≤ (a i).rows.length ^ 64
  have c := Cap.fixed_power w.rows.count 64
  have p := Binary.pow (Binary.ofNum h.count) hm
  apply cases_word (P := P) (Binary.le p (Binary.ofNum c))
  · let e := @Subtype.val α P
    have t : Items (Γ.reindex e) (fun i => a (e i)) (fun i => l (e i)) := Word.reindex h e
    have b := Radix.bounded (c.reindex e) (p.reindex e) (fun z => z.property)
    have r := block (w.reindex e) t (hm.reindex e) b (fun z => pos (e z))
    apply Archive.Records.congr r
    intro z
    dsimp only [e,Function.comp_apply]
    rw [ite_eq_left (show (l z.val).length ^ m z.val ≤ (a z.val).rows.length ^ 64 from z.property)]
  · apply Archive.Records.congr (Archive.none _ id)
    intro z
    dsimp only
    rw [ite_eq_right (show ¬ (l z.val).length ^ m z.val ≤ (a z.val).rows.length ^ 64 from z.property),List.map_nil]

theorem tails (w : Ready Γ a) (h : Mark Γ a x) :
    Blocks Γ a (fun i => Models.tails (a i).rows (x i)) := by
  let n := fun i => (a i).rows.length + 1
  let l := fun i => Models.conjugates (a i).rows (x i)
  apply collect (w.rows.count.add (Num.const Γ 1)) (fun i j =>
    if (l i).length ^ j ≤ (a i).rows.length ^ 64 then lists (l i) j else [])
  exact restricted (w.lift n) ((h.classes w).lift n) (Num.finIndex Γ n)
    (fun z => (a z.1).class_pos _)

end GI.LogSquared.Wide.Wire.MatchPlay
end
