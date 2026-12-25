module

public import GIE.Seeds.Optimal

@[expose] public section

/-! # Routing every selected pivot in each incident block -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

open GIE.Drawing

structure Routing (P : Setup n) (k : ℕ) (L : Finset (Triple n)) where
  shortest : P.Minimum k
  plan : P.Plan k L
  tip : Finset (Fin n) → Fin n → Fin n
  interior : Finset (Fin n) → Fin n → Finset (Fin n)
  valid : ∀ D ∈ P.blocks, Arms P.G (D ∩ P.gates k) (P.tips L D) (P.zone k D)
    (tip D) (interior D)

variable {P} {k : ℕ} {a b : Triple n} {L : Finset (Triple n)}

theorem Plan.draw (o : P.Plan k L) (s : P.Minimum k) : Nonempty (P.Routing k L) := by
  have h (D) : ∃ g f, D ∈ P.blocks →
      Arms P.G (D ∩ P.gates k) (P.tips L D) (P.zone k D) g f := by
    by_cases d : D ∈ P.blocks
    · obtain ⟨g,f,w⟩ := arms (A := D ∩ P.gates k) (o.permits _ d)
        (fun _ _ v => v) (by
          intro z a
          obtain ⟨x,l,r,g⟩ := in_doors.mp a
          exact ⟨x,mem_inter.mpr ⟨l,r⟩,g⟩)
      exact ⟨g,f,fun _ => w⟩
    · exact ⟨id,fun _ => ∅,fun m => (d m).elim⟩
  choose g f w using h
  exact ⟨s,o,g,f,w⟩

namespace Routing
variable (r : P.Routing k L)
include r

theorem interior_clear (d : D ∈ P.blocks) (u : pivot a ∈ P.tips L D) :
    Disjoint (r.interior D (pivot a)) (P.gates k) :=
  disjoint_left.mpr fun _ h => r.shortest.no_gate ((r.valid _ d).sub _ u h)

theorem misses (d : D ∈ P.blocks) (u : pivot a ∈ P.tips L D) (m : b ∈ L) :
    pivot b ∉ r.interior D (pivot a) := by
  intro t
  have v := (r.valid _ d).sub _ u t
  have e := (r.plan.hinges _ m).incident r.shortest v
  exact disjoint_left.mp ((r.valid _ d).avoid _ u) t (in_tips m (.inr e.symm))

theorem separate (d : D ∈ P.blocks) (e : E ∈ P.blocks)
    (u : pivot a ∈ P.tips L D) (v : pivot b ∈ P.tips L E) (h : pivot a ≠ pivot b) :
    Disjoint (r.interior D (pivot a)) (r.interior E (pivot b)) := by
  by_cases q : D = E
  · subst E
    exact (r.valid _ d).apart _ u _ v h
  exact disjoint_left.mpr fun _ l t => q (r.shortest.private_zone
    ((r.valid _ d).sub _ u l) ((r.valid _ e).sub _ v t))

end Routing

end Setup

end GIE.Seeds
