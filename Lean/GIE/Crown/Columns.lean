module

public import GIE.Model.Graphs
public import GITheory.Group.Composition
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

/-! # Simultaneous column permutations in a complete bipartite graph minus a matching -/

noncomputable section
namespace GIE.Crown

open Equiv
open scoped Classical

abbrev Vertex (q : ℕ) := Bool × Fin q

def graph (q : ℕ) : SimpleGraph (Vertex q) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {q m k : ℕ} (v : Fin m → Vertex q)

def fixes (p : Perm (Vertex q)) :=
  (∀ x y, (graph q).Adj (p x) (p y) ↔ (graph q).Adj x y) ∧ ∀ i, p (v i) = v i

def columns (q : ℕ) : Perm (Fin q) →* Perm (Vertex q) where
  toFun p := (Equiv.refl Bool).prodCongr p
  map_one' := rfl
  map_mul' _ _ := rfl

theorem faithful : Function.Injective (columns q) := by
  intro g h e
  exact Perm.ext fun i => congrArg Prod.snd (congrArg (fun p : Perm (Vertex q) => p (true,i)) e)

theorem untouched (h : m ≤ k) : ∃ e : Fin (q-k) ↪ Fin q, ∀ i, (v i).2 ∉ Set.range e := by
  let f (i : Fin m) := (v i).2
  let U (j : Fin q) := j ∈ Set.range f
  have z : Fintype.card (Fin (q-k)) ≤ Fintype.card {j // ¬U j} := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_fin]
    have p : Fintype.card {j // U j} ≤ m :=
      (Fintype.card_range_le f).trans_eq (Fintype.card_fin _)
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le z
  refine ⟨⟨fun i => (g i).val,Subtype.val_injective.comp g.injective⟩,?_⟩
  rintro i ⟨a,ha⟩
  exact (g a).property ⟨i,ha.symm⟩

theorem copy (h : m ≤ k) :
    ∃ f : Perm (Fin (q-k)) →* Perm (Vertex q), Function.Injective f ∧ ∀ p, fixes v (f p) := by
  obtain ⟨e,he⟩ := untouched v h
  refine ⟨(columns q).comp (Perm.viaEmbeddingHom e),
    faithful.comp (Perm.viaEmbeddingHom_injective e),fun p => ⟨?_,?_⟩⟩
  · intro x y
    exact and_congr Iff.rfl (not_congr ((Perm.viaEmbeddingHom e p).injective.eq_iff))
  · intro i
    exact Prod.ext rfl (Perm.viaEmbedding_apply_of_notMem p e _ (he i))

end GIE.Crown
