module

public import GIReduce.LogSquared.Positions.TreeCutAligned

@[expose] public section

/-!
# Short-circuiting complete coset comparisons with an additive charge
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (U : Blocks.Sections.Cover F F G V) {B X Y : Submodule F V} (hb : U.Stable B)


variable {Q : Type} {R : Q → Type} {fee : Q → ℕ} {a b : ℕ} {S T : Set G}

structure Plan {Q : Type} (R : Q → Type) (fee : Q → ℕ) {G : Type} [Group G]
    (S : Set G) (n : ℕ) where
  program : Query R (Stack.Reply S)
  bound : ∀ r, ((program.requests r).map fee).sum ≤ n

def rename (p : Plan R fee S a) (e : S = T) : Plan R fee T a :=
  e ▸ p

def widen (p : Plan R fee S a) (e : a ≤ b) : Plan R fee S b :=
  ⟨p.program,fun r => (p.bound r).trans e⟩

def finish {H : Type} [Group H] {W : Set H} (p : Plan R fee W a)
    (f : Stack.Reply W → Stack.Reply S) : Plan R fee S a where
  program := p.program.bind fun x => .done (f x)
  bound r := by
    rw [Query.requests_bind, Query.requests, List.append_nil]
    exact p.bound r

def proceed (needed : S ⊆ T)
    (next : ∀ c : GeneratorCoset G, c.solutions = T → Plan R fee S b)
    (x : Stack.Reply T) : Plan R fee S b := by
  obtain ⟨_ | c,h,_⟩ := x
  · have he : S = ∅ := Set.eq_empty_of_subset_empty (needed.trans h.symm.le)
    exact ⟨.done ⟨none,he.symm,fun _ he => by contradiction⟩,fun _ => Nat.zero_le _⟩
  · exact next c h

def sequence (needed : S ⊆ T) (p : Plan R fee T a)
    (next : ∀ c : GeneratorCoset G, c.solutions = T → Plan R fee S b) :
    Plan R fee S (a+b) where
  program := p.program.bind fun x => (proceed needed next x).program
  bound r := by
    rw [Query.requests_bind,List.map_append,List.sum_append]
    exact Nat.add_le_add (p.bound r) ((proceed needed next _).bound r)

end Cut

end Mixed
end GI.LogSquared.Positions
end

