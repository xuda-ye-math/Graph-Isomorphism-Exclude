module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Pull
public import GIReduce.Algebra.Finite.Multiplicative
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# Scalar operations for multiplicative transport

The scalar may live in a subalgebra. Its representation only needs a
unit word, multiplication, equality and a bound on word length. A
faithful permutation table is supplied independently for the source.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Image Atom GI.FiniteAlgebra

variable {α : Type}

structure Data (Γ : Context α) (H : α → Type) [∀ a, Group (H a)]
    (encode : ∀ a, H a → Bits) : Prop where
  size : ∃ B, Num Γ B ∧ ∀ a x, (encode a x).length ≤ B a
  one : Word Γ (fun a => encode a 1)
  mul : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y : ∀ b, H (e b), Word Δ (fun b => encode (e b) (x b)) →
    Word Δ (fun b => encode (e b) (y b)) →
    Word Δ (fun b => encode (e b) (x b * y b))
  eq : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y : ∀ b, H (e b), Word Δ (fun b => encode (e b) (x b)) →
    Word Δ (fun b => encode (e b) (y b)) →
    Num Δ (fun b => bit (x b = y b))

abbrev Available : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    (H : α → Type) [∀ a, CommGroup (H a)] [∀ a, DecidableEq (H a)]
    [∀ a, Finite (H a)] [∀ a, IsCyclic (H a)]
    (f : ∀ a, (v a).G →* H a) (y : ∀ a, H a) (encode : ∀ a, H a → Bits),
    Data Γ H encode → Num Γ (fun a => (v a).n) →
    PermList Γ (fun a => (s a).map (v a).act) →
    Word (Γ.bindFin (fun a => (s a).length))
      (fun z => encode z.1 (f z.1 ((s z.1).get z.2))) →
    Word Γ (fun a => encode a (y a)) →
    Word Γ (fun a => reply (v a).act (Transport.multiplicative (v a).D.ρ (v a).D.points
      ((s a).map fun g => (g,f a g)) (y a)))

namespace Data

variable {Γ : Context α} {H : α → Type} [∀ a, Group (H a)]
    {encode : ∀ a, H a → Bits} (D : Data Γ H encode)

include D

theorem weaken {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Data Δ (fun b => H (e b)) (fun b => encode (e b)) := by
  obtain ⟨B,hB,sz⟩ := D.size
  refine ⟨⟨_,hB.weaken inc,fun b => sz (e b)⟩,D.one.weaken inc,?_,?_⟩
  · intro γ Θ g next
    exact D.mul (e := e ∘ g) ⟨next.port ∘ inc.port,
      fun i c => (next.value _ c).trans (inc.value i _)⟩
  · intro γ Θ g next
    exact D.eq (e := e ∘ g) ⟨next.port ∘ inc.port,
      fun i c => (next.value _ c).trans (inc.value i _)⟩

theorem liftFin (n : α → ℕ) :
    Data (Γ.bindFin n) (fun z => H z.1) (fun z => encode z.1) :=
  D.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem reindex {β : Type} (e : β → α) :
    Data (Γ.reindex e) (fun b => H (e b)) (fun b => encode (e b)) :=
  D.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem product (x y : ∀ a, H a) (hx : Word Γ (fun a => encode a (x a)))
    (hy : Word Γ (fun a => encode a (y a))) :
    Word Γ (fun a => encode a (x a * y a)) :=
  D.mul (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ x y hx hy

theorem compare (x y : ∀ a, H a) (hx : Word Γ (fun a => encode a (x a)))
    (hy : Word Γ (fun a => encode a (y a))) :
    Num Γ (fun a => bit (x a = y a)) :=
  D.eq (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ x y hx hy

end Data
end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
