module

public import Isomorphism.Quartic.Affine.Digit.Cursor
public import Isomorphism.Quartic.Affine.Digit.Stabilizer
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# The live digit word

The first frame contains the right multiplier accumulated so far. The
suffix is the digit argument. The fixed branch only compares the two
vectors. On success it returns the entire current list with this multiplier
as representative, including the case of an empty generating list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.RAM.Quartic GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} {α : Type} {Γ : Context α}

structure Live (Γ : Context α) (z : α → Case i) (q : ∀ a, (z a).M.G) : Prop where
  right : Scan.Table Γ (fun a => (z a).u (q a))
  basic : Visible Γ z

namespace Live

variable {z : α → Case i} {q : ∀ a, (z a).M.G}

theorem read (h : Word Γ (fun a => (z a).live (q a))) : Live Γ z q := by
  unfold Case.live at h
  obtain ⟨r,s⟩ := Fields.split h
  exact ⟨r,Visible.read s⟩

variable (h : Live Γ z q)
include h

theorem write : Word Γ (fun a => (z a).live (q a)) :=
  (Fields.frame_word h.right).append h.basic.write

theorem classify :
    Word Γ (Flow.tagged (fun a => (z a).moving) (fun a => (z a).live (q a))) := by
  have middle : Word Γ (fun a => [(z a).moving]) := by
    apply (Word.iteEq h.basic.moving (Num.const Γ 1) (Word.bit Γ true) (Word.bit Γ false)).congr
    intro a
    cases e : (z a).moving <;> simp [bit]
  exact middle.append h.write

theorem terminate : Word Γ (fun a => (z a).stop (q a)) := by
  have same := row_equal (p := fun a => (z a).p) (V := fun a => (z a).M.V)
    (fun a => (z a).M.coords) (fun a => (z a).v) (fun a => (z a).T.target)
    h.basic.source h.basic.target
  have yes : Word Γ (fun a => false :: Solvable.reply (z a).u (some ⟨(z a).T.gens,q a⟩)) :=
    (Word.bit Γ false).append ((Word.bit Γ true).append (Word.append h.basic.gens h.right))
  apply (Word.iteEq same (Num.const Γ 1) yes (Word.const Γ [false,false])).congr
  intro a
  unfold Case.stop
  classical
  exact ite_congr (propext (bit_eq _)) (fun _ => rfl) (fun _ => rfl)

end Live

namespace Case

theorem fixed_advance (z : Case i) (E : GI.Vector.Affine.Short.Engine) (q : z.M.G)
    (h : z.moving = false) : z.advance E q = z.stop q := by
  unfold advance
  cases e : z.T.inspect z.hs with
  | fixed _ => rfl
  | moved w => simp [moving,e] at h

end Case

end GI.RAM.First.Quartic.Inflation.Affine.Digit

