module

public import GIE.Seeds.Roles
public import GIE.Drawing.Bound

@[expose] public section

/-! # The set of all possible endpoints and the exclusion of distance one -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

def gates (k : ℕ) := univ.filter fun x => ∃ y, P.cross x y ∧ P.Go k x y

variable {P} {i j k : ℕ}

@[simp] theorem gate_iff : x ∈ P.gates k ↔ ∃ y, P.cross x y ∧ P.Go k x y := by simp [gates]

theorem gate_member (g : x ∈ P.gates k) : P.member x := by
  obtain ⟨_,l,_⟩ := gate_iff.mp g
  exact l.1

theorem Leg.gate (l : P.Leg k i x z) : x ∈ P.gates k := by
  obtain ⟨y,j,a,b,rfl⟩ := l.finish
  exact gate_iff.mpr ⟨y,a,l.walk.append b⟩

theorem gate_like (g : x ∈ P.gates k) (e : P.diag x = P.diag y) : y ∈ P.gates k := by
  obtain ⟨z,l,p⟩ := gate_iff.mp g
  obtain ⟨f,m⟩ := P.coh.links e
  exact gate_iff.mpr ⟨f z,l.transfer (m z).1,p.transfer (m z).1⟩

theorem Minimum.bound (s : P.Minimum k) (d : D ∈ P.blocks) :
    (D ∩ P.gates k).card < P.h := by
  obtain ⟨A,u,S,t,b⟩ := P.central
  have eq : (D ∩ P.gates k).card = (A ∩ P.gates k).card := by
    obtain ⟨i,l,rfl⟩ := P.represent.mp d
    obtain ⟨j,r,rfl⟩ := P.represent.mp u
    obtain ⟨f,a⟩ := P.common (l.trans r.symm)
    exact card_equiv f fun z => by
      rw [mem_inter,mem_inter,(a z).2.2]
      exact and_congr_right fun _ =>
        ⟨fun g => gate_like g (a z).2.1,fun g => gate_like g (a z).2.1.symm⟩
  rw [eq]
  apply lt_of_le_of_lt _ (t.small u)
  apply card_le_card
  intro i h
  obtain ⟨l,r⟩ := mem_inter.mp h
  obtain ⟨y,c,p⟩ := gate_iff.mp r
  have q := P.belong c.2.1
  have e := (P.identify u l).2
  have yS := b _ q.2 (fun k => c.2.2 (e.trans k.symm)) (P.self q.1)
  rw [← e] at t ⊢
  exact c.rim s p t yS

theorem Minimum.gates (s : P.Minimum k) : (P.gates k).card ≤ P.blocks.card * P.h := by
  have sub : P.gates k ⊆ P.blocks.biUnion (fun D => D ∩ P.gates k) := by
    intro x g
    obtain ⟨D,a,u⟩ := gate_member g
    exact mem_biUnion.mpr ⟨_,a,mem_inter.mpr ⟨u,g⟩⟩
  apply (card_le_card sub).trans
  exact card_biUnion_le.trans ((sum_le_sum (fun D u => (s.bound u).le)).trans_eq
    (by rw [sum_const,smul_eq_mul]))

abbrev scale (h : ℕ) := 8192*h^2

theorem apart (p : P.Go k x y) (a : P.cross x y) (m : scale P.h ≤ P.t) : 2 ≤ k := by
  by_contra! u
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact a.diff p.eq
  · have e := Routes.sparse P.eg P.hh (P.gates 1)
    have l : (P.t+1) * (P.gates 1).card ≤ GIE.Density.size P.G (P.gates 1) := by
      apply GIE.Density.lower
      intro i v
      obtain ⟨j,b,d⟩ := gate_iff.mp v
      apply b.many.trans_le
      apply card_le_card
      intro z h
      have t := P.in_fiber.mp h
      have f := d.transfer t.symm
      exact GIE.Density.mem_nbr.mpr ⟨gate_iff.mpr ⟨_,(b.transfer t.symm).swap,f.swap⟩,f.edge.2.2⟩
    have w := card_pos.mpr (show (P.gates 1).Nonempty from ⟨_,gate_iff.mpr ⟨_,a,p⟩⟩)
    exact (Nat.not_succ_le_self _) ((Nat.le_of_mul_le_mul_right (l.trans e) w).trans m)

end Setup

end GIE.Seeds
