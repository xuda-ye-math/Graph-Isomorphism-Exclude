module

public import Equivalence.Ree.Mirror
public import GITheory.Group.Wilson.Long

@[expose] public section

/-!
# The 26 coordinates for F4

The numbers after `.inr` are indices in the certified root list.
The zero-weight positions after `.inl` are simple Cartan vectors.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open GI.Wilson GI.Wilson.Point

namespace Large

def index : Point → Fin 4 ⊕ ℕ
  | m4 => .inr 44 | m3 => .inr 16 | m2 => .inr 8
  | m1 => .inr 2 | z => .inl (2 : Fin 4) | p1 => .inr 9
  | p2 => .inr 18 | p3 => .inr 26 | p4 => .inr 47
  | am4 => .inr 36 | am3 => .inr 31 | am2 => .inr 25
  | am1 => .inr 3 | az => .inl (3 : Fin 4) | ap1 => .inr 11
  | ap2 => .inr 33 | ap3 => .inr 37 | ap4 => .inr 41
  | bm4 => .inr 40 | bm3 => .inr 24 | bm2 => .inr 17
  | bm1 => .inr 19 | bp1 => .inr 10 | bp2 => .inr 27
  | bp3 => .inr 32 | bp4 => .inr 45

set_option maxHeartbeats 1200000 in
def frame : Frame .F4 Point where
  index := index
  valid := by
    intro j
    cases j <;> simp only [index, validAt] <;> try decide
    · exact (show (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) from by decide)
    · exact (show (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) from by decide)
  inj := fun i j => (show ∀ a b, index a = index b → a = b from by decide) i j
  card := by rw [Nat.card_eq_fintype_card, points]; rfl

def reflect : Point → Point
  | m4 => p4 | m3 => p3 | m2 => p2 | m1 => p1
  | z => z | p1 => m1 | p2 => m2 | p3 => m3
  | p4 => m4 | am4 => ap4 | am3 => ap3 | am2 => ap2
  | am1 => ap1 | az => az | ap1 => am1 | ap2 => am2
  | ap3 => am3 | ap4 => am4 | bm4 => bp4 | bm3 => bp3
  | bm2 => bp2 | bm1 => bp1 | bp1 => bm1 | bp2 => bm2
  | bp3 => bm3 | bp4 => bm4

theorem reflect_twice : Function.Involutive reflect := by
  intro j
  cases j <;> rfl

theorem reflect_eq (j : Point) :
    oppositeAt .F4 (frame.index j) (frame.index (reflect j)) := by
  change oppositeAt .F4 (index j) (index (reflect j))
  cases j <;> simp only [index, reflect, oppositeAt] <;> first | rfl | decide

variable {K : Type} [Field K] [CharP K 2]

def rep (K : Type) [Field K] [CharP K 2] :
    adjointGroup .F4 K →* ((Point → K) ≃ₗ[K] Point → K) :=
  frame.rep K

theorem faithful [Finite K] : Function.Injective (rep K) :=
  frame.faithful

theorem negative (i : Fin 4) (a : K) (v : Point → K) (j : Point) :
    rep K (yElement i a) v j = rep K (xElement i a) (v ∘ reflect) (reflect j) :=
  frame.opposition reflect reflect_eq reflect_twice i a v j

end Large

end GI.Equivalence.Ree
