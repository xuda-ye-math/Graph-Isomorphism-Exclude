module

public import GIModel.Graph
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# A shared path for an ordered list of prescribed images

Each original vertex receives two leaves. A path starts at an extra leaf,
and its j-th successor is adjacent to the j-th marked original vertex.
The root of the path is the unique leaf whose neighbor is not original.
-/
namespace GI.Recovery

inductive Vertex (n m : ℕ)
  | base (x : Fin n)
  | pin (x : Fin n) (b : Bool)
  | path (j : Fin (m+1))
  deriving DecidableEq, Fintype

namespace Gadget
open Vertex

variable {n m : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n)

def Edge : Vertex n m → Vertex n m → Prop
  | base x, base y => G.Adj x y
  | base x, pin y _ => x = y
  | pin y _, base x => x = y
  | base x, path j => ∃ i, j = i.succ ∧ x = f i
  | path j, base x => ∃ i, j = i.succ ∧ x = f i
  | path i, path j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | _, _ => False

def graph : SimpleGraph (Vertex n m) where
  Adj := Edge G f
  symm := by
    constructor
    intro x y h
    cases x <;> cases y <;> simp only [Edge] at h ⊢ <;> first | exact h | exact h.symm
  loopless := by
    constructor
    intro x
    cases x <;> simp [Edge]

def Thin {V : Type} (A : SimpleGraph V) (x : V) : Prop :=
  ∀ y z, A.Adj x y → A.Adj x z → y = z

def Original {V : Type} (A : SimpleGraph V) (x : V) : Prop :=
  ∃ y z, A.Adj x y ∧ A.Adj x z ∧ y ≠ z ∧ Thin A y ∧ Thin A z

theorem thin_map {V : Type} {A B : SimpleGraph V} (e : A ≃g B)
    {x : V} (h : Thin A x) : Thin B (e x) := by
  intro y z
  obtain ⟨u,rfl⟩ := e.surjective y
  obtain ⟨v,rfl⟩ := e.surjective z
  exact fun hu hv => congrArg e (h u v (e.map_adj_iff.mp hu) (e.map_adj_iff.mp hv))

theorem original_map {V : Type} {A B : SimpleGraph V} (e : A ≃g B)
    {x : V} (h : Original A x) : Original B (e x) := by
  obtain ⟨y,z,hy,hz,ne,ty,tz⟩ := h
  exact ⟨e y,e z,e.map_adj_iff.mpr hy,e.map_adj_iff.mpr hz,e.injective.ne ne,
    thin_map e ty,thin_map e tz⟩

theorem pin_thin (x : Fin n) (b : Bool) : Thin (graph G f) (pin x b) := by
  intro y z hy hz
  cases y <;> cases z <;> simp [graph,Edge] at hy hz; simp [hy,hz]

theorem base_original (x : Fin n) : Original (graph G f) (base x) :=
  ⟨pin x true, pin x false, show x = x from rfl, show x = x from rfl, by simp,
    pin_thin G f x true, pin_thin G f x false⟩

theorem Original.not_thin {V : Type} {A : SimpleGraph V} {x : V}
    (h : Original A x) : ¬ Thin A x := by
  obtain ⟨y,z,hy,hz,ne,_⟩ := h
  exact fun t => ne (t y z hy hz)

theorem succ_not_thin (i : Fin m) : ¬ Thin (graph G f) (path i.succ) := by
  intro h
  have he := h (base (f i)) (path i.castSucc)
    (by simp [graph,Edge]) (by simp [graph,Edge])
  cases he

theorem thin_path_neighbor {i : Fin (m+1)} {y : Vertex n m}
    (ha : (graph G f).Adj (path i) y) (ht : Thin (graph G f) y) : y = path 0 := by
  cases y with
  | base x => exact ((base_original G f x).not_thin ht).elim
  | pin x b => exact False.elim ha
  | path j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact (succ_not_thin G f j ht).elim

theorem original_iff (v : Vertex n m) :
    Original (graph G f) v ↔ ∃ x, v = base x := by
  refine ⟨fun h => ?_, ?_⟩
  · cases v with
    | base x => exact ⟨x,rfl⟩
    | pin x b => exact (h.not_thin (pin_thin G f x b)).elim
    | path i =>
      obtain ⟨y,z,hy,hz,ne,ty,tz⟩ := h
      exact (ne ((thin_path_neighbor G f hy ty).trans (thin_path_neighbor G f hz tz).symm)).elim
  · rintro ⟨x,rfl⟩
    exact base_original G f x

end Gadget
end GI.Recovery
