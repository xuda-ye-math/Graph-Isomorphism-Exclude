module

public import GIE.Seeds.Fans

@[expose] public section

/-! # A density lower bound for the central color -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

open GIE.Drawing

variable {P} {j k : ℕ}

theorem Leg.avoids (a : P.Leg k j y z) (s : P.Minimum k) (l : 0 < j) (r : j < k) :
    Disjoint (P.gates k) (P.role z) :=
  disjoint_left.mpr fun _ g v =>
    a.outside s l r (P.transfer (gate_member g) (P.in_role.mp v))

/-- Use t edges for each block, even when several blocks reach the same
middle vertex. The branch vertex on the other end identifies its block. -/
theorem Leg.capacity (a : P.Leg k j y z) (s : P.Minimum k) (l : 0 < j) (r : 2*j ≤ k) :
    P.blocks.card * P.t ≤ scale P.h * (P.blocks.card * P.h + (P.role z).card) := by
  choose x X f w using fun d : ↥P.blocks => a.fan s l r d.property
  let E := univ.sigma X
  have g (d : ↥P.blocks) := mem_inter.mp (w d).atGate
  have b (i : Sigma fun _ : ↥P.blocks => Fin n) (u : i ∈ E) := (mem_sigma.mp u).2
  have z₁ := a.avoids s l (by omega)
  have q : Diagram P.G (P.gates k ∪ P.role z) E
      (fun i => x i.fst) (fun i => i.snd) (fun i => f i.fst i.snd) := by
    refine ⟨fun i _ => mem_union_left _ (g i.fst).2,
      fun i u => mem_union_right _ ((w i.fst).target (b i u)),?_,?_,?_,?_,?_⟩
    · intro i u e
      exact disjoint_left.mp z₁ (g i.fst).2 (e.symm ▸ (w i.fst).target (b i u))
    · rintro ⟨D,i⟩ _ ⟨F,j⟩ _ m n
      have same : D = F := Subtype.ext (P.unique D.property F.property (g D).1
        (m.symm ▸ (g F).1))
      subst F
      exact congrArg (fun a => Sigma.mk D a) n
    · intro i u
      apply disjoint_left.mpr
      intro v h t
      have c := mem_sdiff.mp ((w i.fst).inside _ (b i u) h)
      exact (mem_union.mp t).elim (s.no_gate c.1) c.2
    · rintro ⟨D,i⟩ u ⟨F,j⟩ v e
      by_cases eq : D = F
      · subst F
        exact (w D).apart i (b _ u) j (b _ v) (fun c => e (congrArg (Sigma.mk D) c))
      apply disjoint_left.mpr
      intro y p q
      exact eq (Subtype.ext (s.private_zone
        (mem_sdiff.mp ((w D).inside i (b _ u) p)).1
        (mem_sdiff.mp ((w F).inside j (b _ v) q)).1))
    · exact fun i u => ((w i.fst).route _ (b i u)).route
  have card : E.card = P.blocks.card * P.t := by
    unfold E
    rw [card_sigma,sum_congr (s₂ := univ) (g := fun _ => P.t) rfl (fun d _ => (w d).width),
      sum_const,smul_eq_mul,card_univ,Fintype.card_coe]
  rw [← card]
  exact (q.bound P.eg P.hh).trans (Nat.mul_le_mul_left _
    ((card_union_le _ _).trans (Nat.add_le_add_right s.gates _)))

end Setup

end GIE.Seeds
