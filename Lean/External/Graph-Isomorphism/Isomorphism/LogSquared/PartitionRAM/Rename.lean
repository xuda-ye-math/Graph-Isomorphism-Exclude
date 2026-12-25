module

public import Isomorphism.LogSquared.PartitionRAM.Action
public import Isomorphism.LogSquared.ReplayRAM.AssemblyJoint
public import Isomorphism.LogSquared.WideRAM.First

@[expose] public section

/-! # Relabel the next question without reading or changing any reply -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Replay
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses Job Site Phase)

theorem rename_step {Q : Type} (p q : Q → Bits × Bits) (same : ∀ z, (p z).2 = (q z).2)
    {l : List Q} {w v : Bits} {b : Bool} (h : Served (l.map q) w b v) :
    ∃ u, Served (l.map p) w b u ∧ (b = true → u = v) ∧
      (b = false → ∃ z, u = (p z).1 ∧ v = (q z).1) := by
  induction l generalizing w with
  | nil =>
    cases h
    exact ⟨_,.endOf _,fun _ => rfl,by simp⟩
  | cons z l ih =>
    obtain ⟨x,y,hx⟩ : ∃ x y, p z = (x,y) := ⟨_,_,rfl⟩
    obtain ⟨a,r,ha⟩ : ∃ a r, q z = (a,r) := ⟨_,_,rfl⟩
    have hr : y = r := by rw [← show (p z).2 = y from by rw [hx],same,ha]
    subst r
    rw [List.map_cons,ha] at h
    rw [List.map_cons,hx]
    cases h with
    | ask =>
      exact ⟨_,.ask _ _ _,by simp,fun _ => ⟨z,by rw [hx],by rw [ha]⟩⟩
    | read _ _ s =>
      obtain ⟨u,g,h₁,h₂⟩ := ih s
      exact ⟨u,.read _ _ g,h₁,h₂⟩

theorem rename {α : Type} {Γ : Formula.Context α} {Q : α → Type} {out : α → Bits}
    (l : ∀ i, List (Q i)) (p q : ∀ i, Q i → Bits × Bits)
    (same : ∀ i z, (p i z).2 = (q i z).2)
    (play : Plays Γ (fun i => (l i).map (p i)) out)
    (write : ∀ {β : Type} (f : β → α) (z : ∀ i, Q (f i)),
      Word (Γ.reindex f) (fun i => (p (f i) (z i)).1) →
        Word (Γ.reindex f) (fun i => (q (f i) (z i)).1)) :
    Plays Γ (fun i => (l i).map (q i)) out := by
  intro β f w v b h hw
  choose u hu hu' send using fun i => rename_step (p (f i)) (q (f i)) (same (f i)) (h i)
  have r := play f hu hw
  have ask : Num (Γ.reindex f) (fun i => bit (b i = false)) := by
    apply (r.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
    intro i
    cases hs : b i <;> simp [report,bit]
  apply cases_word ask
  · let g := @Subtype.val β (fun i => b i = false)
    choose z hp hq using fun i : {i // b i = false} => send i.val i.property
    have data := write (f ∘ g) z (((r.reindex g).drop (Num.const _ 1)).congr fun i => by
      change (report _ (b i.val) (u i.val)).drop 1 = _
      rw [i.property,hp i]
      rfl)
    apply ((Word.bit _ true).append data).congr
    intro i
    rw [i.property,hq i]
    rfl
  · let g := @Subtype.val β (fun i => ¬ b i = false)
    apply (r.reindex g).congr
    intro i
    dsimp only [Function.comp_apply,g]
    rw [hu' i.val (Bool.eq_true_of_not_eq_false i.property)]

end GI.LogSquared.PartitionRAM
end
