module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Descend

@[expose] public section

/-!
# One total step of the refinement loop

After the selector proves simplicity the upper node remains fixed.
This permits a fixed iteration count without adding a stopping bit
or any extra data to the loop state.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

open scoped IsMulCommutative GI.Vector.Affine.Frame.Chief.Elementary

section

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {B : M.NormalNode} (e : Elementary M B)

def move : Decision e.frame → Elementary M B
  | .inl C => (e.descend C).val
  | .inr _ => e

def tick := move e (e.frame.select e.positive)

theorem move_q (s : Decision e.frame) : (move e s).q = e.q := by
  cases s <;> rfl

theorem tick_q (k : ℕ) : (tick^[k] e).q = e.q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',tick,move_q,ih]

end

variable {α β : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}
    {B : ∀ i, (M i).NormalNode}
    {e : ∀ i, Elementary (M i) (B i)}

namespace Interval

variable (h : Interval (M := M) (B := B) Γ u e)
include h

theorem step (s : ∀ i, Decision (e i).frame)
    (hs : Word Γ (fun i => decision (e i).frame (s i))) :
    PermList Γ (fun i => (move (e i) (s i)).upper.gens.map (u i)) := by
  let A := fun i => ∃ C, s i = .inl C
  have ha : Num Γ (fun i => bit (A i)) := by
    apply Word.congr (hs.iteTop (Num.const Γ 1).ones (Num.const Γ 0).ones)
    intro i
    dsimp only [A]
    cases s i with
    | inl C => rw [bit_true ⟨C,rfl⟩]; rfl
    | inr _ => rw [bit_false (by simp)]; rfl
  apply cases_word ha
  · let f := @Subtype.val α A
    choose C hc using fun y : {i // A i} => y.property
    have hr : Word (Γ.reindex f) (fun y => Elimination.rows (e (f y)).coordinates.tests
        (C y).rows) := by
      apply ((hs.reindex f).drop (Num.const _ 1)).congr
      intro y
      dsimp only [f,Function.comp_apply]
      rw [hc y]
      rfl
    apply Word.congr ((h.reindex f).descend C hr)
    intro y
    dsimp only [f]
    rw [hc y]
    rfl
  · apply Word.congr (h.upper.reindex Subtype.val)
    intro y
    dsimp only
    cases he : s y.val with
    | inl C => exact False.elim (y.property ⟨C,he⟩)
    | inr _ => rfl

theorem tick_word :
    PermList Γ (fun i => (tick (e i)).upper.gens.map (u i)) :=
  h.step _ h.selector

end Interval
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

