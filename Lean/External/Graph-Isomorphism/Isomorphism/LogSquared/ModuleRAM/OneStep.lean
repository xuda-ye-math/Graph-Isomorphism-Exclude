module

public import Isomorphism.LogSquared.ModuleRAM.Read
public import Isomorphism.LogSquared.ModuleRAM.Descent

@[expose] public section

/-! # One charged step of simple-submodule extraction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ModuleTest

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open scoped _root_.Classical

namespace Positive

variable (v : Positive)

def cut : Prop := ∃ C, v.x.frame.select v.pos = Sum.inl C

theorem tag :
    (if (Affine.decision v.x.frame (v.x.frame.select v.pos)).headD false
    then 1 else 0) = bit v.cut := by
  unfold cut
  cases v.x.frame.select v.pos <;> simp [Affine.decision, bit]

theorem fixed (h : ¬ v.cut) : v.next = v := by
  unfold next
  cases e : v.x.frame.select v.pos with
  | inl C => exact (h ⟨C,e⟩).elim
  | inr => rfl

variable {α : Type} {Γ : Context α} (z : α → Positive)

theorem step (w : Word Γ (fun i => (z i).x.input)) :
    Word Γ (fun i => (z i).next.x.input) := by
  have alg := (Action.read (fun i => (z i).x) w).select Nonunit.twisted (fun i => (z i).pos)
  have flag : Num Γ (fun i => bit (z i).cut) := by
    apply (alg.iteTop (Num.const _ 1).ones (Num.const _ 0).ones).congr
    intro i
    dsimp only
    rw [← tag (z i),apply_ite ones]
  let P := fun i => (z i).cut
  apply cases_word flag
  · let f := @Subtype.val α P
    choose C e using fun i : Subtype P => show (z (f i)).cut from i.2
    have hc : Word (Γ.reindex f) (fun i =>
        Elimination.rows (z (f i)).x.coords.tests (C i).rows) := by
      apply ((alg.reindex f).drop (Num.const _ 1)).congr
      intro i
      simp only [Function.comp_apply,e]
      rfl
    apply (Action.recover (fun i => (z (f i)).x) (w.reindex f) C hc).congr
    intro i
    change _ = (z (f i)).next.x.input
    rw [next,e i]
    rfl
  apply (w.reindex (@Subtype.val α (fun i => ¬ P i))).congr
  intro i
  rw [fixed (z i.1) i.2]
  rfl

end Positive

end GI.LogSquared.ModuleTest
end
