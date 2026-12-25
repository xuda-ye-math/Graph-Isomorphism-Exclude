module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Pieces
public import GITheory.Abelian.Letters.Reindex

@[expose] public section

/-!
# Testing one prescribed subset of each admissible size

When at least five letters remain, a transposition outside the
source subset corrects parity. Thus every allowed size can be
tested on any prescribed subset. Each chosen quotient is nonzero.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating

open Equiv Module GI.FiniteAlgebra

variable {Ω F V : Type} [Fintype Ω] [DecidableEq Ω] [Field F]
  [AddCommGroup V] [Module F V]

theorem transport_sets {B C : Finset Ω} (h : B.card = C.card)
    (hs : B.card = Nat.card Ω ∨ B.card + 5 ≤ Nat.card Ω) :
    ∃ g : alternatingGroup Ω, B.map g.val.toEmbedding = C := by
  rw [Nat.card_eq_fintype_card] at hs
  rcases hs with hs | hs
  · refine ⟨1,?_⟩
    rw [Finset.eq_univ_of_card B hs,Finset.eq_univ_of_card C (h.symm.trans hs)]
    exact Finset.eq_univ_of_card _ (by rw [Finset.card_map,Finset.card_univ])
  obtain ⟨f,hf⟩ := GI.Abelian.Letters.perm_of_card h
  rcases Int.units_eq_one_or (Perm.sign f) with he | he
  · exact ⟨⟨f,Perm.mem_alternatingGroup.mpr he⟩,hf⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp
    (show 1 < Bᶜ.card by rw [Finset.card_compl]; omega)
  let g := f * swap x y
  have hg : g ∈ alternatingGroup Ω := by
    unfold g
    rw [Perm.mem_alternatingGroup,map_mul,he,Perm.sign_swap hxy,neg_mul_neg,one_mul]
  refine ⟨⟨g,hg⟩,Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map,h])⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ht
  rw [← hf]
  refine Finset.mem_map.mpr ⟨u,hu,?_⟩
  change f u = f (swap x y u)
  rw [swap_apply_of_ne_of_ne (fun h : u = x => Finset.mem_compl.mp hx (h ▸ hu))
    (fun h : u = y => Finset.mem_compl.mp hy (h ▸ hu))]

theorem proper_iff_line (ρ : ProjectiveRight F (alternatingGroup Ω) V) (B : Finset Ω) :
    (∃ v, v ∉ kernel ρ B) ↔ ∃ φ : Dual F V, φ ≠ 0 ∧ Line ρ (unused B) φ := by
  constructor
  · rintro ⟨v,hv⟩
    rw [kernel,mem_annihilator] at hv
    obtain ⟨φ,h⟩ := not_forall.mp hv
    obtain ⟨hl,hn⟩ := not_imp.mp h
    exact ⟨φ,fun hφ => hn (by rw [hφ]; rfl),hl⟩
  · rintro ⟨φ,hφ,hl⟩
    obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hφ
    exact ⟨v,fun h => hv (h φ hl)⟩

namespace Slot

variable (S : Slot F V)

theorem prescribed (B : Finset S.Ω) (h : S.eligible B.card) :
    ∃ v, v ∉ kernel S.ρ B := by
  obtain ⟨hs,_,C,hC,v,hv⟩ := h
  obtain ⟨g,hg⟩ := transport_sets hC (by rwa [hC])
  refine ⟨S.ρ.act g⁻¹ v,?_⟩
  rw [← hg]
  exact mt ((inner S.ρ g⁻¹).mem_iff C v).mp hv

theorem test (B : Finset S.Ω) :
    S.eligible B.card ↔
      (B.card = Nat.card S.Ω ∨ B.card + 5 ≤ Nat.card S.Ω) ∧
      2^B.card * (Nat.card S.Ω).choose B.card ≤ (finrank F V)^32 ∧
      ∃ φ : Dual F V, φ ≠ 0 ∧ Line S.ρ (unused B) φ := by
  rw [← proper_iff_line]
  exact ⟨fun h => ⟨h.1,h.2.1,S.prescribed B h⟩,fun h => ⟨h.1,h.2.1,B,rfl,h.2.2⟩⟩

theorem prescribed_line (B : S.Label) :
    ∃ φ : Dual F V, φ ≠ 0 ∧ Line S.ρ (unused B.val) φ :=
  (proper_iff_line S.ρ _).mp (S.prescribed _ (by rw [S.card B]; exact S.chosen))

theorem nonzero (B : S.Label) : Nontrivial (S.pieces.W B) := by
  obtain ⟨v,hv⟩ := S.prescribed B.val (by rw [S.card B]; exact S.chosen)
  exact ⟨S.pieces.q B v,0,mt (S.q_zero B v).mp hv⟩

end Slot
end GI.Vector.Coordinates.Alternating
