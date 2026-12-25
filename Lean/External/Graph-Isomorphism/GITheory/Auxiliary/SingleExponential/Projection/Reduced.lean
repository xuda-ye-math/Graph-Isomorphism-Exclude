module

public import GITheory.Auxiliary.SingleExponential.Projection.Coefficients

@[expose] public section

/-!
# Return a projected question to its original permutation group

The retained side keeps its original correction and its original
projective matrices. No element of the extra scalar kernel is sent
to a recursive call.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite

namespace Lifts

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : ProjectiveRight F G V} (L : Lifts ρ)
    (A : Type*) [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    (hc : ∀ g x (a : A), ρ.act g (op a • x) = op a • ρ.act g x)
    {E : Subalgebra F (RowEnd F V)} (h : Cross (L.side A hc).operators E)

theorem raw_mem (t : L.group) : (L.action t).val ∈ (L.side A hc).operators := by
  refine Or.inr ⟨(t,1),?_⟩
  rw [Side.eval,show extend (1 : (L.side A hc).coeffˣ) = 1 from map_one _,mul_one]
  rfl

include h in
theorem commutes (g : G) (x : V) (b : E) :
    ρ.act g (op b • x) = op b • ρ.act g x := by
  obtain ⟨t,rfl⟩ := L.onto g
  obtain ⟨c,hc'⟩ := L.coherent t
  have e := congrArg (fun z : RowEnd F V => z.unop x)
    (h _ (L.raw_mem A hc t) b.val b.property).symm
  change push (b.val.unop x) (L.action t) = b.val.unop (push x (L.action t)) at e
  rw [hc',hc',map_smul] at e
  exact (smul_right_injective V c.ne_zero) e

def reduced : Pair F G V A E where
  D := ⟨ρ,L.one,hc⟩
  commutes := L.commutes A hc h
  cross a b x := congrArg (fun z : RowEnd F V => z.unop x)
    (h _ ((L.side A hc).coeff_mem (show coeff F A V a ∈ (L.side A hc).coeff from ⟨a,rfl⟩))
      b.val b.property).symm

variable [Module.Finite F A]

theorem projected (x y : V) :
    (L.side A hc).question E x y = L.label ⁻¹' (L.reduced A hc h).solutions x y := by
  ext t
  constructor
  · rintro ⟨u,v,hu⟩
    obtain ⟨a,ha⟩ := L.backward A hc t u
    rw [ha] at hu
    refine ⟨a,v,?_⟩
    rw [Pair.move_apply,Context.move_apply]
    exact hu
  · rintro ⟨a,v,ha⟩
    obtain ⟨u,hu⟩ := L.forward A hc t a
    rw [Pair.move_apply,Context.move_apply] at ha
    refine ⟨u,v,?_⟩
    rw [hu]
    exact ha

theorem proper {x y : V} (hp : (L.side A hc).question E x y ≠ Set.univ) :
    (L.reduced A hc h).solutions x y ≠ Set.univ := by
  intro e
  apply hp
  rw [L.projected A hc h,e,Set.preimage_univ]

end Lifts

end GI.Auxiliary.SingleExponential.Model
