module

public import Equivalence.Ree.Mirror

@[expose] public section

/-!
# The 7 coordinates for G2

The numbers after `.inr` are indices in the certified root list.
The zero-weight positions after `.inl` are simple Cartan vectors.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag

namespace Small

def index : Fin 7 → Fin 2 ⊕ ℕ
  | 0 => .inr 8 | 1 => .inr 4 | 2 => .inr 1
  | 3 => .inl (1 : Fin 2) | 4 => .inr 5 | 5 => .inr 9
  | 6 => .inr 11

set_option maxHeartbeats 1200000 in
def frame : Frame .G2 (Fin 7) where
  index := index
  valid := by
    intro j
    fin_cases j <;> simp only [index, validAt] <;> try decide
    · exact (show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) from by decide)
  inj := fun i j => (show ∀ a b, index a = index b → a = b from by decide) i j
  card := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; rfl

def reflect : Fin 7 → Fin 7
  | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 3
  | 4 => 2 | 5 => 1 | 6 => 0

theorem reflect_twice : Function.Involutive reflect := by
  intro j
  fin_cases j <;> rfl

theorem reflect_eq (j : Fin 7) :
    oppositeAt .G2 (frame.index j) (frame.index (reflect j)) := by
  change oppositeAt .G2 (index j) (index (reflect j))
  fin_cases j <;> simp only [index, reflect, oppositeAt] <;> first | rfl | decide

variable {K : Type} [Field K] [CharP K 3]

def rep (K : Type) [Field K] [CharP K 3] :
    adjointGroup .G2 K →* ((Fin 7 → K) ≃ₗ[K] Fin 7 → K) :=
  frame.rep K

theorem faithful [Finite K] : Function.Injective (rep K) :=
  frame.faithful

theorem negative (i : Fin 2) (a : K) (v : Fin 7 → K) (j : Fin 7) :
    rep K (yElement i a) v j = rep K (xElement i a) (v ∘ reflect) (reflect j) :=
  frame.opposition reflect reflect_eq reflect_twice i a v j

end Small

end GI.Equivalence.Ree
