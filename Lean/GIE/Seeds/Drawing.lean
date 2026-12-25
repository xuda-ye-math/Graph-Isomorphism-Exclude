module

public import GIE.Seeds.Routing

@[expose] public section

/-! # An ordered drawing on the small set of gates -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

variable {P} {k : ℕ} {a b d : Triple n} {L : Finset (Triple n)}

open GIE.Drawing

namespace Routing
variable (r : P.Routing k L)

def start (a : Triple n) := r.tip (P.leftEnd a) (pivot a)
def finish (a : Triple n) := r.tip (P.rightEnd a) (pivot a)
def sides (a : Triple n) :=
  r.interior (P.leftEnd a) (pivot a) ∪ r.interior (P.rightEnd a) (pivot a)
def channel (a : Triple n) := insert (pivot a) (r.sides a)

theorem left (u : a ∈ L) : r.start a ∈ P.leftEnd a ∧ r.start a ∈ P.gates k :=
  mem_inter.mp ((r.valid _ (r.plan.hinges _ u).left).base _ (in_tips u (.inl rfl)))

theorem right (u : a ∈ L) : r.finish a ∈ P.rightEnd a ∧ r.finish a ∈ P.gates k :=
  mem_inter.mp ((r.valid _ (r.plan.hinges _ u).right).base _ (in_tips u (.inr rfl)))

theorem avoids (u : a ∈ L) (v : b ∈ L) : pivot b ∉ r.sides a :=
  fun t => (mem_union.mp t).elim
    (r.misses (r.plan.hinges _ u).left (in_tips u (.inl rfl)) v)
    (r.misses (r.plan.hinges _ u).right (in_tips u (.inr rfl)) v)

theorem apart (u : a ∈ L) (v : b ∈ L) (e : a ≠ b) :
    Disjoint (r.channel a) (r.channel b) := by
  have l := r.plan.hinges _ u
  have t := r.plan.hinges _ v
  have w : pivot a ≠ pivot b := fun h => e (r.plan.fresh u v h)
  rw [channel,channel,disjoint_insert_left,disjoint_insert_right,sides,sides]
  refine ⟨fun m => (mem_insert.mp m).elim w (r.avoids v u),r.avoids u v,?_⟩
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨r.separate l.left t.left (in_tips u (.inl rfl)) (in_tips v (.inl rfl)) w,
    r.separate l.left t.right (in_tips u (.inl rfl)) (in_tips v (.inr rfl)) w⟩,
    ⟨r.separate l.right t.left (in_tips u (.inr rfl)) (in_tips v (.inl rfl)) w,
    r.separate l.right t.right (in_tips u (.inr rfl)) (in_tips v (.inr rfl)) w⟩⟩

theorem diagram : Diagram P.G (P.gates k) L r.start r.finish r.channel := by
  refine ⟨fun _ h => (r.left h).2,fun _ h => (r.right h).2,?_,?_,?_,
    fun _ h _ q => r.apart h q,?_⟩
  · intro i m e
    have h := r.plan.hinges _ m
    exact h.diff (P.unique h.left h.right (r.left m).1 (e.symm ▸ (r.right m).1))
  · intro i m j n u v
    have h := r.plan.hinges _ m
    have q := r.plan.hinges _ n
    exact r.plan.simple m n (Prod.ext
      (P.unique h.left q.left (r.left m).1 (u.symm ▸ (r.left n).1))
      (P.unique h.right q.right (r.right m).1 (v.symm ▸ (r.right n).1)))
  · intro i m
    have h := r.plan.hinges _ m
    rw [channel,disjoint_insert_left,sides,disjoint_union_left]
    exact ⟨h.outside r.shortest,r.interior_clear h.left (in_tips m (.inl rfl)),
      r.interior_clear h.right (in_tips m (.inr rfl))⟩
  · intro i m
    have h := r.plan.hinges _ m
    exact (((r.valid _ h.left).path _ (in_tips m (.inl rfl))).join
      ((r.valid _ h.right).path _ (in_tips m (.inr rfl)))).route

end Routing

theorem Plan.bound (o : P.Plan k L) (s : P.Minimum k) :
    L.card ≤ scale P.h * (P.blocks.card * P.h) := by
  obtain ⟨r⟩ := o.draw s
  exact (r.diagram.bound P.eg P.hh).trans (Nat.mul_le_mul_left _ s.gates)

end Setup

end GIE.Seeds
