module

public import Isomorphism.LogSquared.RelativeRAM.Table.Ticket

@[expose] public section

/-! # Numbering and removing the single auxiliary point -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.RAM.ShortRead
open GI.Quartic.Large.Linear.Engine.Pairs (transport project)
variable {α : Type} {Γ : Formula.Context α} {s d : α → ℕ}
    {H : α → Type} [∀ i, Group (H i)] (R : ∀ i, Numbered (d i) (s i) (H i))

theorem to_full (g : ∀ i, Wreath (H i) (Fin 1)) (hn : Num Γ s)
    (hg : Scan.Table Γ (fun i => (R i).action ((Tables.Pair.base (H i)) (g i)))) :
    Scan.Table Γ (fun i => Wreath.numbered 1 (R i).action (g i)) := by
  let q := fun _ : α => 1
  apply ShortRead.row_table (q := q) R g hn (Num.const Γ 1)
  refine ⟨Word.congr (Scan.Table.identity (Num.const Γ 1)) ?_, Word.congr (hg.liftFin q) ?_⟩
  · intro i
    exact congrArg (Codec.permutation 1).put (Subsingleton.elim _ _)
  intro z
  exact congrArg (fun k : Fin 1 => (Codec.permutation (s z.1)).put
    ((R z.1).action ((g z.1).base k))) (Subsingleton.elim 0 z.2)

theorem full_coset (a : ∀ i, GeneratorCoset (H i)) (hn : Num Γ s)
    (ha : Word Γ (fun i => Pullback.coset (R i).action (a i))) :
    Word Γ (fun i => Pullback.coset (Wreath.numbered 1 (R i).action) (Wide.Room.copy (a i))) := by
  let z := fun i => Wide.Room.copy (a i)
  let v := fun i => (R i).action.comp (Tables.Pair.base (H i))
  have base : Word Γ (fun i => Pullback.coset (v i) (z i)) := by
    apply ha.congr
    intro i
    exact projected_coset (v i) (Tables.Pair.embed (H i)) (a i)
  have h := transport v (fun i => Wreath.numbered 1 (R i).action)
    (fun i => some (z i)) hn
    (fun e inc g hg => to_full (fun b => R (e b)) g (hn.weaken inc) hg)
    ((Word.bit Γ true).append base)
  exact h.drop (Num.const Γ 1)

theorem remove_point (z : ∀ i, Answer (Wreath (H i) (Fin 1))) (hn : Num Γ s)
    (hz : Word Γ (fun i => Pullback.reply (Wreath.numbered 1 (R i).action) (z i))) :
    Word Γ (fun i => QuarticJoined.reply (R i)
      (shrink (R i) ((z i).map (GeneratorCoset.project (Tables.Pair.base (H i)))))) := by
  let v := fun i => (R i).action.comp (Tables.Pair.base (H i))
  have h := transport (fun i => Wreath.numbered 1 (R i).action) v z
    ((Num.const Γ 1).add ((Num.const Γ 1).mul hn))
    (fun e inc g hg => QuarticProjection.Listed.Anchor.local_table (q := fun _ => 1)
      (fun i => R (e i)) g (fun _ => 0) (Num.const _ 1) (hn.weaken inc) (Num.const _ 0) hg) hz
  exact GI.Quartic.TableRAM.shrinkWord R _ hn
    (h.congr fun i => project (R i).action (Tables.Pair.base (H i)) (z i))

end GI.LogSquared.Wide.Wire.RelativeRun
end
