module

public import GIReduce.Algebra.Finite.Scalar.Closure
public import GITheory.Algebra.Finite.Solvable.Reduced

@[expose] public section

/-!
# Detecting nilpotents and computing the Frobenius fixed basis

All kernel computations use the supplied generator rows and separating
probes. A nontrivial kernel of the power map already gives the nilpotents
needed for a common-kernel cut. Otherwise the algebra is reduced and a
basis of the fixed space suffices for splitting.
-/

namespace GI.FiniteAlgebra

open Module

namespace Coordinates

variable {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
    (a : Coordinates F V)

def nullRows (f : V → V) : List V :=
  kernelRows a.gens (a.tests.map fun c => fun x => c (f x))

theorem nullRows_length (f : V → V) : (a.nullRows f).length = a.gens.length :=
  kernelRows_length _ _

theorem nullRows_exact (T : End F V) :
    rowSpan F (a.nullRows T) = LinearMap.ker T := by
  have h (t : V → F) (ht : t ∈ a.tests.map fun c => fun x => c (T x)) : LinearOnSpace ⊤ t := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
    exact linearOnSpace_of_linearMap (c.comp T) _
  ext v
  rw [nullRows,kernelRows_correct h le_top,a.spans,and_iff_right Submodule.mem_top,
    LinearMap.mem_ker]
  constructor
  · exact fun he => a.separates _ fun c hc => he _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  · intro he t ht
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
    exact (congrArg c he).trans (map_zero c)

theorem row_zero (s : List V) (h : (echelon s a.tests).length = 0) : rowSpan F s = ⊥ := by
  obtain ⟨he,_⟩ := echelon_correct s a.tests (fun x _ => a.separates x)
  rw [← he,List.length_eq_zero_iff.mp h]
  simp [rowSpan]

end Coordinates

namespace Solvable

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (a : Coordinates (ZMod p) A)

def nilRows := a.nullRows fun x => x ^ p

theorem power_eq :
    (FiniteField.frobeniusAlgHom (ZMod p) A).toLinearMap.toFun = fun x => x^p := by
  funext x
  exact (FiniteField.frobeniusAlgHom_apply _ _ _).trans (by rw [ZMod.card])

theorem nilRows_exact (z : A) : z ∈ rowSpan (ZMod p) (nilRows a) ↔ z^p = 0 := by
  rw [nilRows,← power_eq]
  change z ∈ rowSpan (ZMod p) (a.nullRows (FiniteField.frobeniusAlgHom (ZMod p) A).toLinearMap) ↔ _
  rw [a.nullRows_exact,LinearMap.mem_ker,AlgHom.toLinearMap_apply,
    FiniteField.frobeniusAlgHom_apply,ZMod.card]

def reducedTest : Bool := (echelon (nilRows a) a.tests).isEmpty

theorem reducedTest_iff : reducedTest a ↔ IsReduced A := by
  rw [reducedTest,List.isEmpty_iff]
  constructor
  · intro h
    apply reduced_of_ker (p := p)
    intro z hz
    have hm := (nilRows_exact a z).mpr hz
    rwa [a.row_zero _ (List.length_eq_zero_iff.mpr h),Submodule.mem_bot] at hm
  · intro h
    have he := echelon_correct (nilRows a) a.tests (fun x _ => a.separates x)
    cases e : echelon (nilRows a) a.tests with
    | nil => rfl
    | cons x xs =>
      rw [e] at he
      dsimp only at he
      have hm : x ∈ rowSpan (ZMod p) (nilRows a) := he.1 ▸ row_mem List.mem_cons_self
      have hx := h.eq_zero x ⟨p,(nilRows_exact a x).mp hm⟩
      exact False.elim ((he.2.ne_zero (⟨0,by simp⟩ : Fin (x::xs).length)) hx)

def fixedRows := echelon (a.nullRows (fun x => x ^ p - x)) a.tests

theorem fixedRows_spec : rowSpan (ZMod p) (fixedRows a) = fixedSpace p A ∧
    LinearIndependent (ZMod p) (fixedRows a).get := by
  obtain ⟨he,hi⟩ := echelon_correct (a.nullRows (fun x => x ^ p - x)) a.tests
    (fun x _ => a.separates x)
  refine ⟨he.trans ?_,hi⟩
  let T := (FiniteField.frobeniusAlgHom (ZMod p) A).toLinearMap - LinearMap.id
  have ht : (fun x : A => x ^ p - x) = T := by
    funext x
    rw [show T = _ from rfl,LinearMap.sub_apply,LinearMap.id_apply,AlgHom.toLinearMap_apply,
      FiniteField.frobeniusAlgHom_apply,ZMod.card]
  rw [ht,a.nullRows_exact]
  rfl

theorem fixedRows_basis : ∃ b : Basis (Fin (fixedRows a).length) (ZMod p) (fixedSpace p A),
    ∀ i, (b i).val = (fixedRows a).get i := by
  obtain ⟨he,hi⟩ := fixedRows_spec a
  rw [rowSpan_range] at he
  exact ⟨(Basis.span hi).map (LinearEquiv.ofEq _ _ he), fun i => by rw [Basis.map_apply,Basis.span_apply]; rfl⟩

end Solvable
end GI.FiniteAlgebra
