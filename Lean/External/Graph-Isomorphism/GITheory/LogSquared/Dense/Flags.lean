module

public import GITheory.LogSquared.Dense.Fibers

@[expose] public section

/-!
# Opposite coordinate flags for two rectangular blocks
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
variable {X Y : Type} [AddCommGroup X] {b : ℕ}

variable (A : AddSubgroup (Fin b → X))

def vanish (p : Fin b → Prop) : AddSubgroup (Fin b → X) where
  carrier := {u | u ∈ A ∧ ∀ j, p j → u j = 0}
  zero_mem' := ⟨A.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun {x y} hx hy => ⟨A.add_mem hx.1 hy.1,fun j hj => by
    rw [Pi.add_apply,hx.2 j hj,hy.2 j hj,zero_add]⟩
  neg_mem' := fun {x} hx => ⟨A.neg_mem hx.1,fun j hj => by rw [Pi.neg_apply,hx.2 j hj,neg_zero]⟩

abbrev before (k : ℕ) := vanish A (fun j => k ≤ j.val)
abbrev after (k : ℕ) := vanish A (fun j => j.val < k)
abbrev column (i : Fin b) := project (before A (i.val+1)) i
abbrev row (i : Fin b) := project (after A i.val) i

theorem empty (p : Fin b → Prop) (hp : ∀ j, p j) : vanish A p = ⊥ :=
  bot_unique fun _ hx => AddSubgroup.mem_bot.mpr (funext fun j => hx.2 j (hp j))

theorem whole (p : Fin b → Prop) (hp : ∀ j, ¬p j) : vanish A p = A :=
  le_antisymm (fun _ hx => hx.1) fun _ hx => ⟨hx,fun j hj => (hp j hj).elim⟩

variable [Finite X]

theorem column_step (i : Fin b) :
    Nat.card (before A (i.val+1)) ≤ Nat.card (before A i.val) * Nat.card (column A i) := by
  apply split_bound
  intro u hu hi
  refine ⟨hu.1,fun j hj => ?_⟩
  by_cases e : j = i
  · rwa [e]
  exact hu.2 j (by omega)

theorem row_step (i : Fin b) :
    Nat.card (after A i.val) ≤ Nat.card (after A (i.val+1)) * Nat.card (row A i) := by
  apply split_bound
  intro u hu hi
  refine ⟨hu.1,fun j hj => ?_⟩
  by_cases e : j = i
  · rwa [e]
  exact hu.2 j (by omega)

end GI.LogSquared.Dense
