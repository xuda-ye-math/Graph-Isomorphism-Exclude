module

public import Isomorphism.LogSquared.MatchRAM.Blocks
public import Isomorphism.LogSquared.ClassRAM.Tables

@[expose] public section

/-! # Fixed short heads and conjugacy class alphabets -/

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

theorem Deck.pos (d : Deck) : 0 < d.rows.length :=
  Nat.lt_of_lt_of_le Nat.card_pos d.card

theorem Mark.classes (h : Mark Γ a x) (w : Ready Γ a) :
    Items Γ a (fun i => Models.conjugates (a i).rows (x i)) :=
  ClassPlay.classes (f := fun i => (a i).act) w.size (fun i => (a i).inj)
    (fun i => (a i).rows) w.rows x h

theorem Deck.class_pos (d : Deck) (g : d.G) :
    0 < (Models.conjugates d.rows g).length := by
  apply List.length_pos_of_mem (a := g)
  rw [Models.mem_conjugates d.all]
  exact IsConj.refl _

theorem heads (w : Ready Γ a) :
    Blocks Γ a (fun i => Models.heads (a i).rows) := by
  apply collect (Num.const Γ 6) (fun i => lists (a i).rows)
  have b := w.lift (fun _ => 6)
  have n := b.rows.count
  have h := Num.finIndex Γ (fun _ => 6)
  apply block b b.rows h _ (fun z => (a z.1).pos)
  exact Radix.bounded (Cap.fixed_power n 6) (Binary.pow (Binary.ofNum n) h)
    (fun z => Nat.pow_le_pow_right (a z.1).pos z.2.isLt.le)

end GI.LogSquared.Wide.Wire.MatchPlay
end
