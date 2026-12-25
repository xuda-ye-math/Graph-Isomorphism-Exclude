module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Handles

@[expose] public section

/-!
# Terminal instructions and a single smaller restriction

A delegated job issues exactly one request. The returning formula sees
only the recorded verdict, including its actual compressed generators.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.HandlesInstruction

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} (E : Encoding D)
    {α : Type} {Γ : Context α} (x : α → Node B read)

theorem terminal (r : ∀ i, (x i).Restriction) (hr : Word Γ (fun i => verdict (x i) (r i))) :
    HandlesInstruction E Γ x (fun i => .terminal (r i)) := by
  intro seen todo cut _
  apply (Replay.tag 0 hr).congr
  intro i
  have ht := (List.append_eq_nil_iff.mp (cut i).symm).2
  rw [ht]
  rfl

theorem smaller (y : α → Node B read) (h : ∀ i, D.Normal (y i))
    (hi : ∀ i, (x i).size.Inherited (y i).size)
    (hd : ∀ i, (y i).size.M < (x i).size.M)
    (convert : ∀ i, (y i).Restriction → (x i).Restriction)
    (send : Word Γ (fun i => E.input (.restrict (y i) (h i))))
    (back : ∀ {β : Type} (e : β → α),
      Word (Γ.reindex e) (fun i => verdict (y (e i)) (D.ruling (y (e i)) (h (e i)))) →
      Word (Γ.reindex e) (fun i =>
        verdict (x (e i)) (convert (e i) (D.ruling (y (e i)) (h (e i)))))) :
    HandlesInstruction E Γ x (fun i => .smaller (y i) (h i) (hi i) (hd i) (convert i)) := by
  intro seen todo cut log
  have one : ∀ i, seen i ++ todo i = [.restrict (y i) (h i)] := fun i => (cut i).symm
  refine cases_word (bit_isZero log.count) ?_ ?_
  · let e := @Subtype.val α (fun i => (seen i).length = 0)
    apply (Replay.tag 1 (send.reindex e)).congr
    intro i
    have eq := one (e i)
    rw [List.length_eq_zero_iff.mp i.property,List.nil_append] at eq
    rw [eq]
    rfl
  · let e := @Subtype.val α (fun i => ¬ (seen i).length = 0)
    have eq : ∀ i, seen (e i) = [.restrict (y (e i)) (h (e i))] ∧ todo (e i) = [] := by
      intro i
      exact (List.append_eq_singleton_iff.mp (one (e i))).resolve_left
        (fun h => i.property (List.length_eq_zero_iff.mpr h.1))
    have recd := (log.reindex e).congr (fun i => (eq i).1)
    have out := recd.read (Num.const _ 0) (fun i => .restrict (y (e i)) (h (e i)))
      (fun _ => []) (fun _ => rfl)
    apply (Replay.tag 0 (back e out)).congr
    intro i
    rw [(eq i).2]
    rfl

end GI.RAM.Auxiliary.SingleExponential.Adaptive.HandlesInstruction
