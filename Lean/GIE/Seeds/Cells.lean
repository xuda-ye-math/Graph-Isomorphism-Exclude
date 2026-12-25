module

public import GIE.Seeds.Blocks

@[expose] public section

/-! # Singleton refinement and the size of a color fiber leaving a block -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

def palette (a : Fin n) : Partition P.G P.t :=
  induced P.G P.C.rest (group P.C P.c) P.c P.t (fun z => z = a)
    (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1.to_iff) (by
      intro x y u v i j l m e
      exact ⟨fun h => ((P.coh.edge e).mp ⟨i,l,h⟩).2.2,
        fun h => ((P.coh.edge e).mpr ⟨j,m,h⟩).2.2⟩)

theorem fixed_iff : (P.palette a).closed x ↔ x ∈ P.part a := P.mem.symm

theorem outside_iff : (P.palette a).outside x ↔ P.C.rest x ∧ x ∉ P.part a := by
  rw [P.mem]
  change (P.C.rest x ∧ ¬reach P.C P.t P.c a x) ↔ _
  tauto

def fiber (x y : Fin n) := univ.filter fun z => P.c x z = P.c x y

@[simp] theorem in_fiber : z ∈ P.fiber x y ↔ P.c x z = P.c x y := by simp [fiber]

theorem fiber_large (a : P.C.rest y) (e : y ∉ P.part x) : P.t < (P.fiber x y).card := by
  by_contra! h
  apply e
  apply P.mem.mpr
  refine ⟨a,?_⟩
  apply small_neighbors (Closure.stable (c := group P.C P.c) (L := P.c) (t := P.t)
    (A := fun i => i = x)) (seed x rfl) y
  rw [← Packing.number]
  exact (card_le_card fun z m => P.in_fiber.mpr (P.coh.swap (mem_filter.mp m).2)).trans h

theorem cell_size (a : P.C.rest y) (e : y ∉ P.part x) :
    P.t < ((P.palette x).cell y).card :=
  (P.palette x).large (P.outside_iff.mpr ⟨a,e⟩)

theorem fiber_same (e : P.c x y = P.c u v) : (P.fiber x y).card = (P.fiber u v).card := by
  obtain ⟨f,g⟩ := P.coh.links e
  apply card_equiv f
  intro z
  rw [P.in_fiber,P.in_fiber,(g _).1,e]

end Setup

end GIE.Seeds
