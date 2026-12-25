module

public import GIE.Seeds.Reject

@[expose] public section

/-! # The union of used ordered block pairs -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

variable {P} {k : ℕ} {a b d : Triple n} {L : Finset (Triple n)}

open GIE.Counting

def forbidden (P : Setup n) (L : Finset (Triple n)) (e : Fin n × Fin n) :=
  (P.part e.1,P.part e.2) ∈ L.image P.ordered

theorem Plan.collisions (o : P.Plan k L) (s : P.Minimum k)
    (p : P.cross x y) (t : P.Go k x y)
    (slack : 8*(L.card*(P.h*P.h)) < P.blocks.card * P.t) :
    Rare (P.pairs x y) (P.forbidden L) := by
  let visits (a : Triple n) :=
    (P.leftEnd a ∩ P.gates k) ×ˢ (P.rightEnd a ∩ P.gates k)
  have sub : (P.pairs x y).filter (P.forbidden L) ⊆ L.biUnion visits := by
    intro i l
    obtain ⟨u,d⟩ := mem_filter.mp l
    obtain ⟨a,h,e⟩ := mem_image.mp d
    have c := p.transfer (P.in_pairs.mp u).symm
    have w := t.transfer (P.in_pairs.mp u).symm
    obtain ⟨m,n⟩ := Prod.mk.inj e
    refine mem_biUnion.mpr ⟨_,h,mem_product.mpr ?_⟩
    rw [m,n]
    exact ⟨mem_inter.mpr ⟨P.self (P.belong c.1).1,gate_iff.mpr ⟨_,c,w⟩⟩,
      mem_inter.mpr ⟨P.self (P.belong c.2.1).1,gate_iff.mpr ⟨_,c.swap,w.swap⟩⟩⟩
  have b (a) (l : a ∈ L) : (visits a).card ≤ P.h * P.h := by
    rw [show visits a = _ from rfl,card_product]
    have f := o.hinges _ l
    exact Nat.mul_le_mul (s.bound f.left).le (s.bound f.right).le
  have q : (L.biUnion visits).card ≤ L.card * (P.h*P.h) :=
    card_biUnion_le.trans ((sum_le_sum b).trans_eq (by rw [sum_const,smul_eq_mul]))
  unfold Rare
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ ((card_le_card sub).trans q))
  rw [(P.projects x y).card]
  exact slack.trans_le (Nat.mul_le_mul (P.role_count p.1) p.many.le)

theorem thin (h : 8*L.card < (P.role z).card) :
    Rare (P.role z) (fun v => v ∈ L.image pivot) :=
  by
    unfold Rare
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 8 ((card_le_card ?_).trans
      (card_image_le (s := L) (f := pivot)))) h
    intro x u
    exact (@mem_filter _ (fun z => z ∈ L.image pivot) (fun _ => Classical.propDecidable _) _ _).mp u |>.2

end Setup

end GIE.Seeds
