module

public import GIE.Seeds.Capacity
public import GIE.Seeds.Reserve

@[expose] public section

/-! # A common pivot for odd and even lengths -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

def leftEnd (a : Triple n) := P.part a.1
def rightEnd (a : Triple n) := P.part a.2.1
abbrev pivot (a : Triple n) := a.2.2
abbrev ordered (a : Triple n) := (P.leftEnd a,P.rightEnd a)

/-- The first arm is one step longer when k is odd. The pivot then lies
in the second block's private zone, as the source of its matching. -/
structure Hinge (P : Setup n) (k : ℕ) (a : Triple n) : Prop where
  long : 2 ≤ k
  across : P.cross a.1 a.2.1
  front : P.Go (k-k/2) a.1 (pivot a)
  back : P.Go (k/2) a.2.1 (pivot a)

variable {P} {k : ℕ} {a b : Triple n}

theorem hinge (a : P.cross x y) (p : P.Go k x y) (h : 2 ≤ k) :
    ∃ z, P.Hinge k (x,y,z) := by
  obtain ⟨z,b,c⟩ := p.factor (show k-k/2+k/2 = k by omega)
  exact ⟨z,h,a,b,c.swap⟩

namespace Hinge

theorem left (h : P.Hinge k a) : P.leftEnd a ∈ P.blocks := (P.belong h.across.1).2
theorem right (h : P.Hinge k a) : P.rightEnd a ∈ P.blocks := (P.belong h.across.2.1).2
theorem diff (h : P.Hinge k a) : P.leftEnd a ≠ P.rightEnd a := h.across.2.2

theorem first (h : P.Hinge k a) : P.Leg k (k-k/2) a.1 (pivot a) :=
  ⟨h.across.1,h.front,_,_,h.across,h.back.swap,by omega⟩

theorem second (h : P.Hinge k a) : P.Leg k (k/2) a.2.1 (pivot a) :=
  ⟨h.across.2.1,h.back,_,_,h.across.swap,h.front.swap,by omega⟩

theorem outside (h : P.Hinge k a) (s : P.Minimum k) : pivot a ∉ P.gates k := by
  have := h.long
  exact fun e => h.second.outside s (by omega) (by omega) (gate_member e)

theorem incident (h : P.Hinge k a) (s : P.Minimum k) (l : pivot a ∈ P.zone k D) :
    D = P.rightEnd a := by
  obtain ⟨z,i,u,_,b,rfl⟩ := in_zone.mp l
  exact (u.unique s h.second (by omega)).1

theorem capacity (h : P.Hinge k a) (s : P.Minimum k) :
    P.blocks.card * P.t ≤ scale P.h * (P.blocks.card * P.h + (P.role (pivot a)).card) :=
  h.second.capacity s (by have := h.long; omega) (by omega)

end Hinge

end Setup

end GIE.Seeds
