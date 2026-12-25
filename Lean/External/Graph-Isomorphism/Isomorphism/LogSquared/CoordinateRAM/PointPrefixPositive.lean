module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixInitial

@[expose] public section

/-! # At positive depth read every pushed letter from the preceding table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

variable {β : Type} {Δ : Formula.Context β} {e : β → α} {a : α → Deck}

variable (k : α → ℕ) {c : ∀ i, (a i).cache}
    (x : ∀ i, (a i).A.Frame) (w : ∀ i, (a i).G) (j : ∀ i, (a i).I)
    (h : Input Γ a) (old : Loaded Γ a c) (hx : FrameWord Γ a x)
    (fit : ∀ i, (a i).A.length (x i) + k i ≤ (a i).N)
    (hw : MoveWord Γ a w) (hj : Word Γ (fun i => (a i).site (j i)))

include h old hx fit hw hj in
theorem positive (pos : ∀ i, 0 < k i)
    (start : Word Γ (fun i => Solvable.reply (a i).U
      (Prefix.atom (a i).A (a i).D (x i) (some (j i)) (w i)))) :
    Word Γ (fun i => Solvable.reply (a i).U
      ((Prefix.arrow (a i).A (a i).D (k i) (c i) (x i) (j i) (w i)).run (a i).F)) := by
  have room := fun i => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (pos i)) (fit i)
  have letters := h.here.extend x hx room j hj
  let l := fun i => (a i).D.letters (j i)
  let m := fun i => (l i).length
  let e := extendBy Γ m
  let y := fun z : Σ i, Fin (m i) =>
    Prefix.push (a z.1).A (x z.1) (j z.1) ((l z.1).get z.2)
  have bound : Fit (fun z : Σ i, Fin (m i) => a z.1) y := by
    intro z
    dsimp only [Function.comp_apply,y]
    rw [Prefix.push_length]
    exact room z.1
  have rd := (h.pull e).readAt (Loaded.pull old e) y letters.entries bound
    (fun z => w z.1) (Word.liftFin hw m)
  apply (h.service.chainMap
    (fun i => Prefix.atom (a i).A (a i).D (x i) (some (j i)) (w i)) l
    (fun i t => Prefix.readAt (a i).A (a i).D (c i)
      (Prefix.push (a i).A (x i) (j i) t) (w i)) start letters.count rd).congr
  intro i
  rw [Prefix.arrow,ite_eq_left (pos i)]

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
