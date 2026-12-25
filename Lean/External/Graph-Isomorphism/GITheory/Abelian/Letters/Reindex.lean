module

public import GITheory.Abelian.Letters.Blocks

@[expose] public section

/-!
# Moving maximal supports by compatible permutations
-/

namespace GI.Abelian.Letters

open Module

variable {R : Type*} [Ring R]

theorem perm_of_card {J : Type*} [Fintype J] {s t : Finset J} (h : s.card = t.card) :
    ∃ f : Equiv.Perm J, s.map f.toEmbedding = t := by
  classical
  have hc : Fintype.card {x // x ∈ s} = Fintype.card {x // x ∈ t} := by
    rw [Fintype.card_coe,Fintype.card_coe,h]
  let e := Fintype.equivOfCardEq hc
  let d := Fintype.equivOfCardEq (show Fintype.card {x // x ∉ s} =
      Fintype.card {x // x ∉ t} by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hc])
  refine ⟨Equiv.subtypeCongr e d,Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map,h])⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  have he : (Equiv.subtypeCongr e d) y = (e ⟨y,hy⟩).val := by
    simp [Equiv.subtypeCongr,Equiv.sumCompl,hy]
  rw [Equiv.coe_toEmbedding,he]
  exact (e _).property

namespace Blocks

variable {J : Type*} (B : Blocks J R) (f : Equiv.Perm J)

def Implemented : Prop := ∃ u : Rˣ, ∀ i, SemiconjBy (u : R) (B.a i : R) (B.a (f i) : R)

theorem op_semi {u : Rˣ} (hu : ∀ i, SemiconjBy (u : R) (B.a i : R) (B.a (f i) : R))
    (s : Finset J) : SemiconjBy (u : R) (B.op s) (B.op (s.map f.toEmbedding)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty,B.op_empty]; exact SemiconjBy.one_right _
  | @insert i s hi ih =>
    have hn : f i ∉ s.map f.toEmbedding := by simpa using hi
    rw [B.op_insert _ _ hi,Finset.map_insert,Equiv.coe_toEmbedding,B.op_insert _ _ hn]
    exact (((hu i).pow_right 2).sub_right (SemiconjBy.one_right _)).mul_right ih

theorem maximal_map (hf : B.Implemented f) {s : Finset J} (hs : B.Maximal s) :
    B.Maximal (s.map f.toEmbedding) := by
  obtain ⟨u,hu⟩ := hf
  refine ⟨?_,?_⟩
  · intro he
    apply hs.nonzero
    apply u.mul_right_inj.mp
    rw [(B.op_semi f hu s).eq,he,zero_mul,mul_zero]
  · intro j hj
    have hi := mt Finset.mem_map_equiv.mpr hj
    have he : SemiconjBy (u : R) (B.diff (f.symm j)) (B.diff j) := by
      simpa only [f.apply_symm_apply,diff] using
        ((hu (f.symm j)).pow_right 2).sub_right (SemiconjBy.one_right _)
    apply u.mul_left_inj.mp
    rw [← (he.mul_right (B.op_semi f hu s)).eq,hs.saturated _ hi,mul_zero,zero_mul]

end Blocks
end GI.Abelian.Letters
