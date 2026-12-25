module

public import GIReduce.Position.Batches.Transversal

@[expose] public section

/-!
# Generators of a subgroup of bounded index

The capped search for right cosets also yields a complete Schreier
transversal. Its residuals generate the subgroup itself. Only a
membership decision, the ambient generator list and the index cap
are needed for the procedure.
-/

namespace GI.Position.Batches

open GI.FiniteAlgebra.Transport Tables.Bounded

variable {S : Type*} [Group S] (K : Subgroup S) (check : S → Bool)
  (ok : ∀ g, check g ↔ g ∈ K) (s : List S) (cap : ℕ)

def smallGenerators : List S :=
  let := cosetEq K check ok
  Sift.schreierList (cosets K) (QuotientGroup.mk 1) s (tails K check ok s cap)

theorem tails_transversal [Finite S] (hi : K.index ≤ cap) :
    Transversal (cosets K) (QuotientGroup.mk 1) s (tails K check ok s cap) := by
  let := cosetEq K check ok
  have hb : Small (cosets K) cap (listGroup s) (QuotientGroup.mk 1) := by
    intro u _
    let := Fintype.ofFinite (S ⧸ K)
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at hi
    exact u.card_le_univ.trans hi
  obtain ⟨rs,hr⟩ := hb.representatives
  simp only [tails,hr,Option.getD_some]
  exact (representatives_valid hr).2

theorem smallGenerators_spec [Finite S] (hs : listGroup s = ⊤) (hi : K.index ≤ cap) :
    listGroup (smallGenerators K check ok s cap) = K ∧
    (smallGenerators K check ok s cap).length ≤ cap * (2*s.length) := by
  let := cosetEq K check ok
  have he : (cosets K).stabilizer (QuotientGroup.mk 1) = K := by
    ext g
    rw [RightAction.mem_stabilizer,cosets_apply,QuotientGroup.eq,inv_inv,mul_one]
  rw [smallGenerators,schreier_correct (tails_transversal K check ok s cap hi),
    hs,top_inf_eq,he,Sift.schreierList_length]
  exact ⟨rfl,Nat.mul_le_mul_right _ (tails_spec K check ok s cap hs hi).1⟩

variable {P : Type*} [Fintype P] [DecidableEq P] (ρ : RightAction S P) (i : P)
  (hs : listGroup s = ⊤)

def stabRows : List (ρ.stabilizer i) :=
  (Sift.stabilizerList ρ i s).pmap (P := fun g => g ∈ ρ.stabilizer i)
    (fun g hg => ⟨g,hg⟩) (by
      intro g hg
      have h : g ∈ listGroup (Sift.stabilizerList ρ i s) := Subgroup.subset_closure hg
      rw [Sift.stabilizerList_correct] at h
      exact h.2)

include hs in
theorem stabRows_generated : listGroup (stabRows s ρ i) = ⊤ := by
  apply Subgroup.map_injective (ρ.stabilizer i).subtype_injective
  rw [← listGroup_map,Subgroup.map_top,Subgroup.subtype_range]
  have he : (stabRows s ρ i).map (ρ.stabilizer i).subtype = Sift.stabilizerList ρ i s := by
    rw [stabRows,List.map_pmap]
    exact (List.pmap_eq_map (f := id) _).trans (List.map_id _)
  rw [he,Sift.stabilizerList_correct,hs,top_inf_eq]

theorem stabRows_length : (stabRows s ρ i).length ≤ Fintype.card P * (2*s.length) := by
  rw [stabRows,List.length_pmap]
  exact Sift.stabilizerList_length _ _ _

end GI.Position.Batches
