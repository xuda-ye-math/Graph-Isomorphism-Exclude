module

public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# Graph problem specification

The vertices are zero-based in the mathematical model. A positive answer
maps vertices of the first input to vertices of the second input.
-/

namespace GI

/-- The degree parameter bounds every vertex, also when the vertex set is empty. -/
def DegreeBound {V : Type*} [Finite V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, (G.neighborSet v).ncard ≤ d

theorem degreeBound_iff_maxDegree_le {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    [DecidableRel G.Adj] : DegreeBound G d ↔ G.maxDegree ≤ d := by
  constructor
  · intro h
    exact G.maxDegree_le_of_forall_degree_le d (fun v => by simpa using h v)
  · intro h v
    simpa using (G.degree_le_maxDegree v).trans h

theorem DegreeBound.mono {V : Type*} [Finite V] {G : SimpleGraph V} {d e : ℕ}
    (h : DegreeBound G d) (hle : d ≤ e) : DegreeBound G e :=
  fun v => (h v).trans hle

/-- A negative answer rules out *all* isomorphisms. A positive answer
exhibits one, in the input-to-output direction. -/
def Correct {n : ℕ} (G H : SimpleGraph (Fin n)) :
    Option (Equiv.Perm (Fin n)) → Prop
  | none => ¬ Nonempty (G ≃g H)
  | some σ => ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}

@[simp] theorem correct_none_iff : Correct G H none ↔ ¬ Nonempty (G ≃g H) := Iff.rfl

@[simp] theorem correct_some_iff :
    Correct G H (some σ) ↔ ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j) := Iff.rfl

/-- Recover an isomorphism without making any choice. -/
def isoOfCorrect (h : Correct G H (some σ)) : G ≃g H where
  toEquiv := σ
  map_rel_iff' := (h _ _).symm

@[simp] theorem isoOfCorrect_apply (h : Correct G H (some σ)) (v : Fin n) :
    isoOfCorrect h v = σ v := rfl

theorem correct_of_iso (e : G ≃g H) : Correct G H (some e.toEquiv) :=
  fun _ _ => e.map_adj_iff.symm

theorem exists_correct_some_iff :
    (∃ σ, Correct G H (some σ)) ↔ Nonempty (G ≃g H) :=
  ⟨fun ⟨_, h⟩ => ⟨isoOfCorrect h⟩, fun ⟨e⟩ => ⟨e.toEquiv, correct_of_iso e⟩⟩

/-- The empty input needs no component or root. -/
theorem correct_empty (G H : SimpleGraph (Fin 0)) :
    Correct G H (some (Equiv.refl _)) :=
  fun i => Fin.elim0 i

end GI
