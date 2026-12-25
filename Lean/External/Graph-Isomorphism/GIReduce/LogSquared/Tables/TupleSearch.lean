module

public import GIReduce.LogSquared.Tables.Finish

@[expose] public section

/-!
# Finding an auxiliary tuple without a supplied basis or subspace
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data

variable {T X : Type} [Group T] [DecidableEq X] {n B E m : ℕ}
    (D : Listing T) (τ : RightAction T (Fin n)) (i : Fin n) (σ : RightAction T X)

def options (u : List X) : ℕ → List (List X)
  | 0 => [[]]
  | k+1 => options u k ++ (tuples u (k+1)).map List.ofFn

omit [DecidableEq X] in
theorem covers {u : List X} (hu : ∀ x, x ∈ u) (xs : List X) (hm : xs.length ≤ m) :
    xs ∈ options u m := by
  induction m with
  | zero =>
    have he : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [options,he]
  | succ m ih =>
    rw [options,List.mem_append]
    rcases hm.eq_or_lt with he | hl
    · right
      rw [← he]
      exact List.mem_map.mpr ⟨_,tuples_all hu _ xs.get,List.ofFn_get _⟩
    exact Or.inl (ih (by omega))

omit [DecidableEq X] in
theorem count (u : List X) (hp : 0 < u.length) (m : ℕ) :
    (options u m).length ≤ (m+1)*u.length^m := by
  induction m with
  | zero => simp [options]
  | succ m ih =>
    rw [options,List.length_append,List.length_map,tuples_size,Nat.succ_mul (m+1)]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp
      (Nat.le_succ m)))) le_rfl

def search [Finite X] (hw : Nat.card X ≤ B) (u : Listing X)
    (hex : ∃ xs : List X, xs.length ≤ m ∧ Good τ i σ xs B E) : Refinement τ i B E :=
  match he : (options u.elements m).find? (test D τ i σ B E) with
  | some xs => finish D τ i σ hw xs ((test_iff D τ i σ xs).mp (List.find?_some he))
  | none => False.elim (by
    obtain ⟨xs,hm,hx⟩ := hex
    exact List.find?_eq_none.mp he xs (covers u.all xs hm) ((test_iff D τ i σ xs).mpr hx))

end GI.LogSquared.Star.Residual
