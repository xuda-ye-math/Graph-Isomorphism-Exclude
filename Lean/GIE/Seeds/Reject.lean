module

public import GIE.Seeds.Orbits

@[expose] public section

/-! # The fraction of ordered pairs whose pivot cannot be added -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

open GIE.Counting

variable {P} {i k : ℕ} {L : Finset (Triple n)}

theorem Leg.rare (a : P.Leg k i x z) (s : P.Minimum k) (l : 0 < i) (r : 2*i ≤ k+1)
    (w : 2 ≤ k) (o : P.Plan k L) (slack : 8*(2*L.card) < P.blocks.card * P.t) :
    Rare (P.pairs x z) (fun p => P.refuse k L p.1 p.2) := by
  let B := (P.pairs x z).filter fun p => P.refuse k L p.1 p.2
  let F := (P.fiber x z).card
  let m := (P.part x ∩ P.role x).card
  let cost (A) := (P.tips L A).card
  have h (u) (v : u ∈ P.role x) :
      (B.filter fun p => p.1 = u).card * P.t ≤ cost (P.part u) * F := by
    obtain ⟨e,p⟩ := P.coh.links (P.in_role.mp v).symm
    have b := a.transfer (p z).1
    have u' := (P.belong b.start).2
    have t := b.local_loss s l r w (o.permits _ u')
    have eq : (B.filter fun p => p.1 = u).card =
        ((P.fiber u (e z)).filter (P.refuse k L u)).card := by
      apply recover Prod.snd (fun _ _ => Prod.ext) (fun a b => ⟨(a,b),rfl,rfl⟩)
      intro q j
      rw [show B = _ from rfl,mem_filter,mem_filter,P.in_pairs,P.in_fiber,j,(p z).1]
    unfold F
    rw [eq,P.fiber_same (p z).1]
    exact t
  have count : B.card * P.t ≤ ((∑ D ∈ P.blocks, cost D) * m) * F := by
    have maps : ∀ i ∈ B, i.1 ∈ P.role x := fun _ u => (P.projects _ _).maps _ (mem_filter.mp u).1
    rw [total (f := Prod.fst) maps,sum_mul,← (P.role_blocks a.start).weight cost,sum_mul]
    exact sum_le_sum h
  have bound : 8 * (∑ D ∈ P.blocks, cost D) < P.blocks.card * P.t :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 8 o.sum) slack
  have z₁ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right bound (P.role_pos a.start))
    (P.pos x z)
  change 8*B.card < _
  apply Nat.lt_of_mul_lt_mul_right (a := P.t)
  rw [Nat.mul_assoc,(P.projects x z).card,(P.role_blocks a.start).card]
  apply (Nat.mul_le_mul_left _ count).trans_lt
  change 8 * (_ * m * F) < P.blocks.card * m * F * P.t
  change 8 * _ * m * F < P.blocks.card * P.t * m * F at z₁
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using z₁

end Setup

end GIE.Seeds
