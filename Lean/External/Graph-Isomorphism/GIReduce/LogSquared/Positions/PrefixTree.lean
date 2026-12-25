module

public import GIReduce.LogSquared.Positions.PrefixStep

@[expose] public section

/-!
# All suffix tests below a frame and the corresponding root condition
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Prefix
variable {G I Q K : Type} [Group G] [Group Q]
    (A : Named G I) (f : G →* Q)

variable (P : Check A K)

def Full : ℕ → G × K → A.Frame → Prop
  | 0, g, x => ∀ i, P g x i
  | n+1, g, x => (∀ i, P g x i) ∧
      ∀ i (v : Letter A i), Full n g (push A x i v)

theorem full_mono {g : G × K} {x : A.Frame} {n : ℕ} (h : Full A P n g x) :
    ∀ i, P g x i := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem full_of_all {n : ℕ} {g : G × K} {x : A.Frame}
    (h : ∀ t, A.length t ≤ A.length x + n → ∀ i, P g t i) : Full A P n g x := by
  induction n generalizing x with
  | zero => exact h x le_rfl
  | succ n ih =>
    refine ⟨h x (Nat.le_add_right _ _),fun i v => ih ?_⟩
    intro t ht
    rw [push_length] at ht
    exact h t (by omega)

theorem full_suffix {n : ℕ} {g : G × K} {x : A.Frame} (h : Full A P n g x)
    (vs : List A.Vectors) (ws : List A.Forms) (hl : vs.length + ws.length ≤ n) :
    ∀ i, P g (vs.reverse ++ x.1,ws.reverse ++ x.2) i := by
  induction n generalizing x vs ws with
  | zero =>
    have hv : vs = [] := List.length_eq_zero_iff.mp (by omega)
    have hw : ws = [] := List.length_eq_zero_iff.mp (by omega)
    subst vs ws
    exact full_mono A P h
  | succ n ih =>
    cases vs with
    | cons v vs =>
      simp only [List.length_cons] at hl
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,push] using
        ih (h.2 v.1 (.inl v.2)) vs ws (by omega)
    | nil =>
      cases ws with
      | nil => exact full_mono A P h
      | cons w ws =>
        simp only [List.length_nil,List.length_cons] at hl
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,push] using
          ih (h.2 w.1 (.inr w.2)) [] ws (by simp only [List.length_nil]; omega)

theorem root_iff (n : ℕ) (g : G × K) :
    Full A P n g ([],[]) ↔ ∀ x, A.length x ≤ n → ∀ i, P g x i := by
  constructor
  · intro h x hx
    simpa using full_suffix A P h x.1.reverse x.2.reverse
      (by rw [List.length_reverse,List.length_reverse]; exact hx)
  · intro h
    apply full_of_all
    simpa [Named.length] using h

end Prefix

end Mixed
end GI.LogSquared.Positions
end

