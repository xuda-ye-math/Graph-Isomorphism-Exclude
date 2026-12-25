module

public import GIMachine.Quartic.Elimination.Result
public import GIMachine.Quartic.Elimination.Lift
public import GIMachine.Graph.Rooted.Formula.Substitution
public import GIReduce.Algebra.Finite.Selection.Labels

@[expose] public section

/-!
# Multiplication in a prime algebra with redundant coordinates

The tests separate elements but need not form a dual basis. Products
are computed in the same supplied coordinates under every extension
of the current input context. This permits nested power and split loops.
-/

namespace GI.RAM.Quartic.Inspect

open Formula GI.FiniteAlgebra Elimination

variable {α : Type} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]

structure Visible (Γ : Context α) (a : ∀ i, Coordinates (ZMod (p i)) (A i)) : Prop where
  prime : Num Γ p
  one : Word Γ (fun i => row (a i).tests 1)
  gens : Word Γ (fun i => rows (a i).tests (a i).gens)
  product : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y : ∀ z, A (e z),
      Word Δ (fun z => row (a (e z)).tests (x z)) →
      Word Δ (fun z => row (a (e z)).tests (y z)) →
      Word Δ (fun z => row (a (e z)).tests (x z * y z))

namespace Visible

variable {Γ : Context α} {a : ∀ i, Coordinates (ZMod (p i)) (A i)} (h : Visible Γ a)

include h

theorem weaken {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Visible Δ (fun z => a (e z)) := by
  refine ⟨h.prime.weaken inc,h.one.weaken inc,h.gens.weaken inc,?_⟩
  intro γ Θ f nxt
  exact h.product (e := e ∘ f) ⟨nxt.port ∘ inc.port,fun i z =>
    (nxt.value (inc.port i) z).trans (inc.value i (f z))⟩

theorem reindex {β : Type} (e : β → α) :
    Visible (Γ.reindex e) (fun z => a (e z)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem liftFin (k : α → ℕ) : Visible (Γ.bindFin k) (fun z => a z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem width : Num Γ (fun i => (a i).tests.length) := Elimination.width h.one

theorem height : Num Γ (fun i => (a i).gens.length) := Elimination.count h.gens

theorem zero : Word Γ (fun i => row (a i).tests 0) := zero_row _ h.width

theorem mul (x y : ∀ i, A i) (hx : Word Γ (fun i => row (a i).tests (x i)))
    (hy : Word Γ (fun i => row (a i).tests (y i))) :
    Word Γ (fun i => row (a i).tests (x i * y i)) :=
  h.product (e := id) ⟨id,fun _ _ => rfl⟩ x y hx hy

theorem scalar {k : α → ℕ} (hk : Num Γ k) :
    Word Γ (fun i => row (a i).tests (algebraMap (ZMod (p i)) (A i) (k i))) := by
  apply (scale_row h.prime (Coeff.cast hk h.prime) h.one).congr
  intro i
  rw [Algebra.smul_def,mul_one]

theorem power (x : ∀ i, A i) (hx : Word Γ (fun i => row (a i).tests (x i)))
    {k : α → ℕ} (hk : Num Γ k) :
    Word Γ (fun i => row (a i).tests (x i ^ k i)) := by
  let v := fun i j => row (a i).tests (x i ^ j)
  let Δ := (Γ.bindFin k).adjoin (fun z => v z.1 z.2.val)
  have start : Word Γ (fun i => v i 0) :=
    h.one.congr (fun _ => congrArg (row _) (pow_zero _).symm)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have next : Word Δ (fun z => v z.1 (z.2.val + 1)) := by
    apply (h.product inc (fun z => x z.1 ^ z.2.val) (fun z => x z.1)
      (Word.input Δ none) (hx.weaken inc)).congr
    intro z
    exact congrArg (row _) (pow_succ _ _).symm
  have bound := (h.width.add (Num.const Γ 1)).add (h.width.mul h.prime)
  exact Word.iterateFin (v := v) start hk next bound
    (fun i j _ => Coeff.vector_length (a i).tests (fun c => c (x i ^ j)))

end Visible

end GI.RAM.Quartic.Inspect
