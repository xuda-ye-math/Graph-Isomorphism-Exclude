module

public import GIReduce.Graph.Recovery.Extend
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Explicit consecutive labels for the uncolored graph

The first n labels are unchanged. Two consecutive pins follow for each
old vertex. Path labels occupy the final interval, including the root.
-/

namespace GI.Recovery.Gadget
open Vertex

variable {n m : ℕ}

def order (n m : ℕ) := n + (n * 2 + (m + 1))

def split : Vertex n m ≃ Fin n ⊕ (Fin n × Bool ⊕ Fin (m+1)) where
  toFun
    | base x => .inl x
    | pin x b => .inr (.inl (x,b))
    | path j => .inr (.inr j)
  invFun
    | .inl x => base x
    | .inr (.inl (x,b)) => pin x b
    | .inr (.inr j) => path j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | ⟨x,b⟩ | j <;> rfl

def index : Vertex n m ≃ Fin (order n m) :=
  let pins := (Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finProdFinEquiv
  let tail := (Equiv.sumCongr pins (Equiv.refl (Fin (m+1)))).trans finSumFinEquiv
  split.trans ((Equiv.sumCongr (Equiv.refl _) tail).trans finSumFinEquiv)

theorem order_le (h : m ≤ n) : order n m ≤ 4 * n + 1 := by unfold order; omega

theorem index_base (x : Fin n) : (index (m := m) (base x)).val = x.val := rfl

theorem index_pin (x : Fin n) (b : Bool) :
    (index (m := m) (pin x b)).val = n + (x.val * 2 + b.toNat) := by
  change n + ((finTwoEquiv.symm b).val + 2 * x.val) = _
  have h : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  omega

theorem index_path (j : Fin (m+1)) :
    (index (n := n) (path j)).val = n + (n * 2 + j.val) := rfl

def numbered (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n) :
    SimpleGraph (Fin (order n m)) := SimpleGraph.comap index.symm (graph G f)

def unnumber (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n) :
    numbered G f ≃g graph G f := SimpleGraph.Iso.comap index.symm _

variable {G H : SimpleGraph (Fin n)} {f g : Fin m ↪ Fin n}

def transfer (e : numbered G f ≃g numbered H g) : graph G f ≃g graph H g :=
  (unnumber G f).symm.trans (e.trans (unnumber H g))

theorem transfer_iff : Nonempty (numbered G f ≃g numbered H g) ↔
    Nonempty (graph G f ≃g graph H g) :=
  ⟨fun ⟨e⟩ => ⟨transfer e⟩,
    fun ⟨e⟩ => ⟨(unnumber G f).trans (e.trans (unnumber H g).symm)⟩⟩

theorem read_index (e : numbered G f ≃g numbered H g) (x : Fin n) :
    (e (index (base x))).val = (restrict (transfer e) x).val := by
  have h := base_eq (transfer e) x
  change index.symm (e (index (base x))) = _ at h
  rw [index.symm_apply_eq.mp h, index_base]

end GI.Recovery.Gadget
