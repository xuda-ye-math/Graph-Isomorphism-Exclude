module

public import GIReduce.Graph.Recovery.Restrict

@[expose] public section

/-!
# Extending an isomorphism that respects the ordered marks
-/

namespace GI.Recovery.Gadget
open Vertex

variable {n m : ℕ} {G H : SimpleGraph (Fin n)} {f g : Fin m ↪ Fin n}
    {σ : Equiv.Perm (Fin n)}

def liftMap (p : Equiv.Perm (Fin n)) : Vertex n m → Vertex n m
  | base x => base (p x)
  | pin x b => pin (p x) b
  | path j => path j

def lift (p : Equiv.Perm (Fin n)) : Equiv.Perm (Vertex n m) where
  toFun := liftMap p
  invFun := liftMap p.symm
  left_inv x := by cases x <;> simp [liftMap]
  right_inv x := by cases x <;> simp [liftMap]

theorem edge_lift (h : Correct G H (some σ)) (mark : ∀ i, σ (f i) = g i)
    (x y : Vertex n m) :
    (graph H g).Adj (lift σ x) (lift σ y) ↔ (graph G f).Adj x y := by
  have adj : ∀ i j, H.Adj (σ i) (σ j) ↔ G.Adj i j := fun i j => (h i j).symm
  cases x <;> cases y <;> simp [graph, lift, liftMap, Edge, ← mark, adj]

def extend (h : Correct G H (some σ)) (mark : ∀ i, σ (f i) = g i) :
    graph G f ≃g graph H g where
  toEquiv := lift σ
  map_rel_iff' := edge_lift h mark _ _

theorem marked_iff :
    Nonempty (graph G f ≃g graph H g) ↔
      ∃ p, Correct G H (some p) ∧ ∀ i, p (f i) = g i :=
  ⟨fun ⟨e⟩ => ⟨restrict e, restrict_correct e, restrict_marks e⟩,
   fun ⟨_,h,mark⟩ => ⟨extend h mark⟩⟩

end GI.Recovery.Gadget
