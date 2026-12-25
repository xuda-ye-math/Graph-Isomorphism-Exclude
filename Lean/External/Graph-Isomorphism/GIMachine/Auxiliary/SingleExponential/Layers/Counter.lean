module

public import GIReduce.Auxiliary.SingleExponential.Layers.Scan
public import GIMachine.Graph.Rooted.Formula.Iterate
public import GIMachine.Graph.Rooted.Formula.Substitution
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# The unique counter of a layer scan

Only the pass bit of an individual test is needed during the loop.
The counter never exceeds the supplied bound. The full exit value
can be read at the final index in the original context.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Layers

open GI.Auxiliary.SingleExponential.Layers Formula First.Image

def flag {Z : Type*} {P : Prop} : Trial Z P → ℕ
  | .pass _ => 1
  | .stop _ => 0

variable {α : Type} {Γ : Context α} {n : α → ℕ} {Z : α → Type*}
    {P : α → ℕ → Prop} (s : ∀ a, Scan (Z a) (n a) (P a))

theorem less {m : α → ℕ} (hm : Num Γ m) (hn : Num Γ n) :
    Num Γ (fun a => bit (m a < n a)) := by
  apply (hm.iteLt hn (Num.const Γ 1) (Num.const Γ 0)).congr
  intro a
  by_cases h : m a < n a <;> simp [h,bit]

theorem active (r : ∀ a, Scan.State (n a) (P a)) (hr : Num Γ (fun a => (r a).val))
    (h : ∀ a, (r a).val < n a)
    (test : Num Γ (fun a => flag ((s a).test (r a).val (h a) (r a).property.2))) :
    Num Γ (fun a => ((s a).tick (r a)).val) := by
  apply (hr.add test).congr
  intro a
  cases e : (s a).test (r a).val (h a) (r a).property.2 with
  | stop z => rw [(s a).stop_tick _ (h a) e]; rfl
  | pass p => exact ((s a).pass_tick _ (h a) e).symm

theorem counter (hn : Num Γ n)
    (step : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (r : ∀ a, Scan.State (n (e a)) (P (e a))), Num Δ (fun a => (r a).val) →
      ∀ h : ∀ a, (r a).val < n (e a),
        Num Δ (fun a => flag ((s (e a)).test (r a).val (h a) (r a).property.2))) :
    Num Γ (fun a => (s a).last.val) := by
  let r := fun a k => ((s a).tick)^[k] (s a).initial
  let y := fun a k => ones (r a k).val
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun t => y t.1 t.2)
  have cur : Num Δ (fun t => (r t.1 t.2).val) := Word.input Δ none
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  refine Word.iterate (v := y) (Num.const Γ 0).ones hn ?_ hn ?_
  · have next : Num Δ (fun t => ((s t.1).tick (r t.1 t.2)).val) := by
      apply cases_word (less cur (hn.weaken inc))
      · let e := @Subtype.val (α × ℕ) (fun t => (r t.1 t.2).val < n t.1)
        have j : Inclusion Γ (Δ.reindex e) (Prod.fst ∘ e) := ⟨some,fun _ _ => rfl⟩
        exact active (fun t => s (e t).1) (fun t => r (e t).1 (e t).2) (cur.reindex e)
          (fun t => t.property) (step j _ (cur.reindex e) (fun t => t.property))
      · apply (cur.reindex Subtype.val).ones.congr
        intro t
        have hi : (r t.val.1 t.val.2).val = n t.val.1 :=
          le_antisymm (r _ _).property.1 (Nat.le_of_not_lt t.property)
        exact congrArg (fun b => ones b.val) ((s t.val.1).end_tick _ hi).symm
    apply next.ones.congr
    intro t
    unfold y r
    rw [Function.iterate_succ_apply']
  · intro a k _
    unfold y
    rw [ones_length]
    exact (r a k).property.1

end GI.RAM.Auxiliary.SingleExponential.Layers
