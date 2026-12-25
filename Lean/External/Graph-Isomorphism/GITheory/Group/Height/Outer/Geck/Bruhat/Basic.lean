module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

/-!
# Abstract data for a Bruhat decomposition

A family of root subgroups has a system of positive roots and
representatives of the simple reflections. The elementary relations,
generation and separation conditions are recorded separately.
-/

namespace GI.Geck.Bruhat

open Subgroup

variable {G ι : Type*} [Group G]

def conjSub (g : G) (K : Subgroup G) : Subgroup G :=
  K.map (MulAut.conj g).toMonoidHom

structure Datum (G ι : Type*) [Group G] where
  pos : ι → Prop
  neg : ι → ι
  simple : Set ι
  X : ι → Subgroup G
  N : Subgroup G
  H : Subgroup G
  σ : N →* Equiv.Perm ι
  rep : simple → N

namespace Datum

variable (D : Datum G ι)

def U : Subgroup G := ⨆ i, ⨆ _ : D.pos i, D.X i

def opposite : Subgroup G := ⨆ i, ⨆ _ : ¬ D.pos i, D.X i

def rest (i : D.simple) : Subgroup G := ⨆ j, ⨆ _ : D.pos j, ⨆ _ : j ≠ i.val, D.X j

def B : Subgroup G := D.U ⊔ D.H

def Generated : Prop :=
  closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = ⊤

def Cells : Prop :=
  ∀ g : G, ∃ u ∈ D.U, ∃ n ∈ D.N, ∃ v ∈ D.U, g = u * n * v

def Separated : Prop :=
  (∀ i, D.X i ≠ ⊥) ∧ ∀ i, ¬ D.pos i → Disjoint (D.X i) D.U

structure Laws : Prop where
  involutive : Function.Involutive D.neg
  sign : ∀ i, D.pos (D.neg i) ↔ ¬ D.pos i
  simple_pos : ∀ i : D.simple, D.pos i
  H_le : D.H ≤ D.N
  kernel : ∀ n : D.N, D.σ n = 1 ↔ n.val ∈ D.H
  perm_neg : ∀ n : D.N, ∀ i, D.σ n (D.neg i) = D.neg (D.σ n i)
  action : ∀ n : D.N, ∀ i, conjSub n.val (D.X i) = D.X (D.σ n i)
  stabilizer : ∀ n : D.N, (∀ i, D.pos i → D.pos (D.σ n i)) → n.val ∈ D.H
  flip : ∀ i : D.simple, D.σ (D.rep i) i = D.neg i
  preserve : ∀ (i : D.simple) (j : ι), D.pos j → j ≠ i → D.pos (D.σ (D.rep i) j)
  support : ∀ (i : D.simple) (j : ι), D.pos j → j ≠ i → ⁅D.X i, D.X j⁆ ≤ D.rest i
  rank_one : ∀ (i : D.simple) (x : G), x ∈ D.X (D.neg i) → x ≠ 1 →
    ∃ a ∈ D.X i, ∃ h ∈ D.H, ∃ b ∈ D.X i, x = a * (D.rep i).val * h * b

end Datum
end GI.Geck.Bruhat
