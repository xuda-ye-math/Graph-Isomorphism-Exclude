module

public import GIMachine.Graph.Recovery.Input

@[expose] public section

/-!
# Enumerating the four kinds of edges of the marked graph

A test on two labels only quantifies over the input vertices and the
positions on the marking path. All tests use the forward label map.
-/

namespace GI.RAM.Recovery

open GI.Recovery GI.Recovery.Gadget Vertex
variable {n m : ℕ}

abbrev Label (n m : ℕ) := Fin (order n m)

def OriginalEdge (r : Rows n) (u v : Label n m) : Prop :=
  ∃ x y, u = index (m := m) (base x) ∧ v = index (m := m) (base y) ∧ y ∈ r x

def Pendant (u v : Label n m) : Prop :=
  ∃ x, u = index (m := m) (base x) ∧ (v = index (m := m) (pin x false) ∨ v = index (m := m) (pin x true))

def Mark (f : Fin m ↪ Fin n) (u v : Label n m) : Prop :=
  ∃ i, u = index (m := m) (base (f i)) ∧ v = index (n := n) (path i.succ)

def Step (u v : Label n m) : Prop :=
  ∃ i : Fin m, u = index (n := n) (path i.castSucc) ∧ v = index (n := n) (path i.succ)

def Forward (f : Fin m ↪ Fin n) (u v : Label n m) : Prop :=
  Pendant u v ∨ Mark f u v ∨ Step u v

theorem step_iff (j k : Fin (m+1)) :
    Step (index (n := n) (path j)) (index (n := n) (path k)) ↔ j.val + 1 = k.val := by
  simp only [Step,Equiv.apply_eq_iff_eq,Vertex.path.injEq]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    rfl
  · intro h
    exact ⟨⟨j.val,by omega⟩,rfl,Fin.ext h.symm⟩

theorem edges_iff (f : Fin m ↪ Fin n) (r : Rows n) (u v : Label n m) :
    adjacent f r (index.symm u) (index.symm v) = true ↔
      OriginalEdge r u v ∨ Forward f u v ∨ Forward f v u := by
  obtain ⟨x,rfl⟩ := index.surjective u
  obtain ⟨y,rfl⟩ := index.surjective v
  cases x <;> cases y <;>
    simp only [Equiv.symm_apply_apply,adjacent,Forward,OriginalEdge,Pendant,Mark]
  all_goals try rw [step_iff,step_iff]
  all_goals simp [Step,linked, and_comm]
  all_goals grind [Bool]

end GI.RAM.Recovery
