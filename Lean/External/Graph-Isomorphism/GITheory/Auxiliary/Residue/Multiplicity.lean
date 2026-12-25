module

public import GITheory.Auxiliary.Residue.Counts

@[expose] public section

/-!
# Multiplicities without constructing simple modules

A shared nonzero label gives a nonzero intertwiner. Split off its image
on both sides and cancel its positive contribution at each label.
Induction on the cardinality of the source proves the full criterion.
The induction is a correctness proof, independent of the algorithm
used to find an invertible intertwiner.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Parts

open GI.FiniteAlgebra Module

variable {R : Type*} [Ring R] [IsSemisimpleRing R]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem split (f : M →ₗ[R] N) : Nonempty (M ≃ₗ[R] f.ker × f.range) := by
  obtain ⟨W,h⟩ := exists_isCompl f.ker
  let e := (f.ker.quotientEquivOfIsCompl W h).symm.trans f.quotKerEquivRange
  exact ⟨(f.ker.prodEquivOfIsCompl W h).symm.trans ((LinearEquiv.refl R _).prodCongr e)⟩

variable [Finite R] [Finite M] [Finite N]

theorem classify (h : ∀ e : Label R, count e M = count e N) :
    Nonempty (M ≃ₗ[R] N) := by
  suffices ∀ k : ℕ, Nat.card M ≤ k → Nonempty (M ≃ₗ[R] N) from this _ le_rfl
  intro k
  induction k using Nat.strong_induction_on generalizing M N with
  | ind k ih =>
    intro hk
    rcases subsingleton_or_nontrivial M with hm|hm
    · rcases subsingleton_or_nontrivial N with hn|hn
      · exact ⟨LinearEquiv.ofSubsingleton _ _⟩
      obtain ⟨_,_,x,hx,_⟩ := transfer (fun e => (h e).symm)
      exact False.elim (hx (Subsingleton.elim _ _))
    obtain ⟨e,⟨x,hx,he⟩,y,hy,hf⟩ := transfer h
    obtain ⟨f,hfx⟩ := same_label e hx he hy hf
    have : Nontrivial f.range := ⟨⟨f.rangeRestrict x,0,fun a => hfx (congrArg Subtype.val a)⟩⟩
    obtain ⟨a⟩ := split f
    obtain ⟨V,hV⟩ := exists_isCompl f.range
    let b := (V.prodEquivOfIsCompl f.range hV.symm).symm
    have hl : Nat.card f.ker < k := by
      refine lt_of_lt_of_le ?_ hk
      rw [Nat.card_congr a.toEquiv,Nat.card_prod]
      have u := Nat.mul_lt_mul_of_pos_left (Finite.one_lt_card (α := f.range))
        (Nat.card_pos (α := f.ker))
      rwa [mul_one] at u
    have hc (l : Label R) : count l f.ker = count l V := by
      have u := ((count_congr a l).symm.trans (h l)).trans (count_congr b l)
      rw [count_mul,count_mul] at u
      exact Nat.eq_of_mul_eq_mul_right (pos l) u
    obtain ⟨v⟩ := ih _ hl hc le_rfl
    exact ⟨(a.trans (v.prodCongr (LinearEquiv.refl _ _))).trans b.symm⟩

theorem classification :
    Nonempty (M ≃ₗ[R] N) ↔ ∀ e : Label R, count e M = count e N :=
  ⟨fun ⟨f⟩ => count_congr f,classify⟩

end GI.Auxiliary.Residue.Parts
