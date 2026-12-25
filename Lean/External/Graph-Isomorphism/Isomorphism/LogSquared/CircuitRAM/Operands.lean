module

public import Isomorphism.LogSquared.CircuitRAM.Trace

@[expose] public section

/-! # Deterministic register allocation by three bounded searches -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

abbrev Instruction := ℕ × ℕ × ℕ

def Legal (k : ℕ) (q : Instruction) :=
  q.1 < k ∧ q.2.1 < k ∧ q.2.2 < k

/-- The first register holds the identity. The following registers hold
the supplied generators, in their given order. Each gate appends a value. -/
def advance {G : Type} [Group G] (l : List G) (q : Instruction) :=
  l ++ [l.getD q.1 1 * l.getD q.2.1 1 * (l.getD q.2.2 1)⁻¹]

def run {G : Type} [Group G] (s : List G) (p : List Instruction) :=
  p.foldl advance (1 :: s)

def LegalProgram (n : ℕ) (p : List Instruction) :=
  ∀ i : Fin p.length, Legal (1+n+i.val) (p.get i)

section
variable {n : ℕ}

def minimum (P : Fin n → Prop) (h : ∃ i, P i) : Fin n :=
  (Finset.univ.filter P).min' (by
    obtain ⟨i,p⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩⟩)

theorem minimum_spec {P : Fin n → Prop} (h : ∃ i, P i) :
    P (minimum P h) ∧ ∀ j : Fin n, j.val < (minimum P h).val → ¬P j := by
  constructor
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  intro j hj p
  exact (not_le_of_gt (show j < minimum P h from hj))
    (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩))

end

variable {G : Type} [Group G] (l : List G) (x : G)

def matchesGate (i j k : Fin l.length) := l.get i * l.get j * (l.get k)⁻¹ = x

def Triple := ∃ i j k, matchesGate l x i j k

variable (h : Triple l x)

def left := minimum (fun i => ∃ j k, matchesGate l x i j k) h

def middle := minimum (fun j => ∃ k, matchesGate l x (left l x h) j k)
  (minimum_spec (P := fun i => ∃ j k, matchesGate l x i j k) h).1

def right := minimum (matchesGate l x (left l x h) (middle l x h))
  (minimum_spec (P := fun j => ∃ k, matchesGate l x (left l x h) j k)
    (minimum_spec (P := fun i => ∃ j k, matchesGate l x i j k) h).1).1

def instruction : Instruction := ((left l x h).val,(middle l x h).val,(right l x h).val)

theorem matches_output : matchesGate l x (left l x h) (middle l x h) (right l x h) := by
  unfold right
  exact (minimum_spec _).1

theorem legal : Legal l.length (instruction l x h) :=
  ⟨(left l x h).isLt,(middle l x h).isLt,(right l x h).isLt⟩

theorem append_value : advance l (instruction l x h) = l ++ [x] := by
  have eq (i : Fin l.length) : l.getD i.val 1 = l.get i := by
    simp [List.getD,i.isLt]
  unfold instruction advance
  dsimp only
  rw [eq,eq,eq]
  exact congrArg (fun y => l ++ [y]) (matches_output l x h)

end GI.LogSquared.StraightLine
end
