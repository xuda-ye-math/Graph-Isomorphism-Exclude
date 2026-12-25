module

public import GIE.Seeds.Drawing
public import GIE.Counting.Coordinates

@[expose] public section

/-! # Uniform marginals of an ordered color and a diagonal class -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

open GIE.Counting

def pairs (x y : Fin n) := univ.filter fun a : Fin n × Fin n => P.c a.1 a.2 = P.c x y

@[simp] theorem in_pairs {q : Fin n × Fin n} : q ∈ P.pairs x y ↔ P.c q.1 q.2 = P.c x y := by
  simp [pairs]

theorem pos (x y : Fin n) : 0 < (P.fiber x y).card :=
  card_pos.mpr ⟨y,P.in_fiber.mpr rfl⟩

theorem projects (x y : Fin n) :
    Counting.Uniform (P.pairs x y) (P.role x) Prod.fst (P.fiber x y).card := by
  refine ⟨fun _ h => P.in_role.mpr (P.coh.start (P.in_pairs.mp h)),?_⟩
  intro u h
  obtain ⟨e,q⟩ := P.coh.links (P.in_role.mp h).symm
  rw [P.fiber_same (q y).1]
  apply recover Prod.snd (fun _ _ => Prod.ext)
    (fun a b => ⟨(a,b),rfl,rfl⟩)
  intro i l
  rw [P.in_pairs,P.in_fiber,l,(q y).1]

theorem projects₂ (x y : Fin n) :
    Counting.Uniform (P.pairs x y) (P.role y) Prod.snd (P.fiber y x).card := by
  refine ⟨fun _ h => P.in_role.mpr (P.coh.start (P.coh.swap (P.in_pairs.mp h))),?_⟩
  intro u h
  obtain ⟨e,q⟩ := P.coh.links (P.in_role.mp h).symm
  rw [P.fiber_same (q x).1]
  apply recover Prod.fst (fun _ _ l r => Prod.ext r l)
    (fun a b => ⟨(b,a),rfl,rfl⟩)
  intro i l
  rw [P.in_pairs,P.in_fiber,l,← (q x).1]
  exact ⟨P.coh.swap,P.coh.swap⟩

theorem role_blocks (g : P.member x) :
    Counting.Uniform (P.role x) P.blocks P.part (P.part x ∩ P.role x).card := by
  refine ⟨fun _ h => (P.belong (P.like g h)).2,?_⟩
  intro D d
  rw [← P.same_count d (P.belong g).2]
  apply card_equiv (Equiv.refl _)
  intro y
  rw [mem_filter,mem_inter,Equiv.refl_apply]
  exact ⟨fun h => ⟨h.2 ▸ P.self (P.belong (P.like g h.1)).1,h.1⟩,
    fun h => ⟨h.2,(P.identify d h.1).2⟩⟩

theorem blocks_pos : 0 < P.blocks.card := card_pos.mpr ⟨_,P.base⟩

theorem role_pos (g : P.member x) : 0 < (P.part x ∩ P.role x).card :=
  card_pos.mpr (P.ample (P.belong g).2 g)

theorem role_count (g : P.member x) : P.blocks.card ≤ (P.role x).card := by
  rw [(P.role_blocks g).card]
  exact Nat.le_mul_of_pos_right _ (P.role_pos g)

end Setup

end GIE.Seeds
