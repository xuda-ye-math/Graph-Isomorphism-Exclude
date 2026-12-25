module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import GITheory.Group.Linear.Weights

@[expose] public section

/-!
# Degree bound for the central quotient of E

The operators given by coset representatives are linearly independent
in End(V). The number of cosets is thus at most the square of the
dimension.
-/

namespace GI.Linear.Core

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]
    {H : Subgroup (V ≃ₗ[K] V)} {A E : Subgroup H} [A.Normal]
    (h : Core A E) (hp : Primitive H)

include h hp

theorem independence {ι : Type*} (g : ι → E)
    (hinj : Function.Injective fun i => (g i : E ⧸ A.subgroupOf E)) :
    LinearIndependent K (fun i => op H (g i).val) := by
  apply linearIndependent_iff'.mpr
  intro s c he i hi
  have hs := independent_of_separation (fun j => weight (g j)) (by
    intro j k hjk
    obtain ⟨f,hf,hk,hj⟩ := h.separator hp (hinj.ne hjk)
    exact ⟨f,fun l => hf (g l),hk,hj⟩) s
    (fun j => c j • op H (g j).val)
    (fun j => (weight _).smul_mem _ (op_mem_weight _)) he i hi
  apply (smul_eq_zero.mp hs).resolve_right
  intro hz
  have := hp.1.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  exact hx ((g i).val.val.injective
    ((congrArg (fun u : Module.End K V => u x) hz).trans (map_zero _).symm))

theorem degree : Nat.card (E ⧸ A.subgroupOf E) ≤ (Module.finrank K V)^2 := by
  let _ := Fintype.ofFinite (E ⧸ A.subgroupOf E)
  have hi := h.independence hp (fun i : E ⧸ A.subgroupOf E => i.out) (by
    intro i j he
    exact (Quotient.out_eq i).symm.trans (he.trans (Quotient.out_eq j)))
  have hc := hi.fintype_card_le_finrank
  rw [Nat.card_eq_fintype_card,pow_two,← Module.finrank_linearMap K K V V]
  exact hc

end GI.Linear.Core
