module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Width
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Handles
public import GIMachine.Graph.Rooted.Formula.Iterate

@[expose] public section

/-!
# Compiling a whole ordered recursion from a single frame
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

open Formula Image

universe u

namespace Machine

variable {X : Type u} {M : Machine X} {α : Type} {Γ : Context α}
    {r : α → X} {c n : α → ℕ}

theorem Handles.run (h : M.Handles Γ r)
    (hi : Word Γ (fun i => M.input (r i))) (hn : Num Γ n)
    (limit : ∀ i, M.fee (r i) ≤ n i) (hc : Num Γ c) (fit : ∀ i, M.Fits (r i) (c i)) :
    Word Γ (fun i => M.answer (r i)) := by
  let s := fun i t => (M.advance^[t]) (M.start (r i))
  let v := fun i t => encode (s i t)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun b => v b.1 b.2)
  have init : Word Γ (fun i => v i 0) :=
    tag 1 (Replay.enter hi (Word.const _ (receipts [])) (Word.const _ []))
  have step : Word Δ (fun b => v b.1 (b.2+1)) := by
    have ha := h.advance Prod.fst some (Δ := Δ) (fun _ _ => rfl)
      (fun b => s b.1 b.2) (Word.input Δ none)
    apply ha.congr
    intro b
    simp only [v,s,Function.iterate_succ_apply']
  have fuel := ((Num.const _ 2).mul hn).add (Num.const _ 1)
  have size : Num Γ (fun i => weight (c i)) :=
    ((Num.const _ 4).mul hc).add (Num.const _ 4)
  have width := (size.mul (hn.add (Num.const _ 1))).add (Num.const _ 2)
  have tape := Word.iterate (v := v) init fuel step width (fun i j _ =>
    ((fit i).width (s i j)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (limit i) 1)) 2))
  apply (payload tape).congr
  intro i
  simp only [v,s,M.enough (r i) (limit i),encode,body_tag]

end Machine
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

