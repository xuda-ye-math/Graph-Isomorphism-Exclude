module

public import GIMachine.Quartic.Elimination.Solve
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# A finite algebra in a given prime-field basis

The ring may be noncommutative. Coordinates are the columns of the
specified basis, in order. A multiplication formula is required under
enlargement of the input context so that it can be reused inside loops.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination

variable {α : Type} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]

structure Visible (Γ : Context α) (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)) : Prop where
  prime : Num Γ p
  size : Num Γ n
  one : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests 1)
  product : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y : ∀ z, A (e z),
      Word Δ (fun z => row (Coordinates.fromBasis (b (e z))).tests (x z)) →
      Word Δ (fun z => row (Coordinates.fromBasis (b (e z))).tests (y z)) →
      Word Δ (fun z => row (Coordinates.fromBasis (b (e z))).tests (x z * y z))

namespace Visible

variable {Γ : Context α} {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)}
    (h : Visible Γ b)
include h

theorem weaken {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Visible Δ (fun z => b (e z)) := by
  refine ⟨h.prime.weaken inc,h.size.weaken inc,h.one.weaken inc,?_⟩
  intro γ Θ f nxt
  exact h.product (e := e ∘ f) ⟨nxt.port ∘ inc.port,fun i z =>
    (nxt.value (inc.port i) z).trans (inc.value i (f z))⟩

theorem reindex {β : Type} (e : β → α) :
    Visible (Γ.reindex e) (fun z => b (e z)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem liftFin (k : α → ℕ) :
    Visible (Γ.bindFin k) (fun z => b z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem mul (x y : ∀ a, A a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a)))
    (hy : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (y a))) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a * y a)) :=
  h.product (e := id) ⟨id,fun _ _ => rfl⟩ x y hx hy

theorem width : Num Γ (fun a => (Coordinates.fromBasis (b a)).tests.length) :=
  Elimination.width h.one

theorem height : Num Γ (fun a => (Coordinates.fromBasis (b a)).gens.length) :=
  h.size.congr fun _ => by rw [Coordinates.fromBasis,List.length_map,List.length_finRange]

theorem zero : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests 0) :=
  zero_row _ h.width

end Visible
end GI.RAM.Quartic.Nonunit
