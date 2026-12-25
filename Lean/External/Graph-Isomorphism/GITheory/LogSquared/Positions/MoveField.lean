module

public import GITheory.LogSquared.Positions.MoveDegree
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Basis.Submodule

@[expose] public section

/-!
# A common finite field of definition with the original dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Descent
open GI.FiniteAlgebra Module
variable {K E G V : Type} [Group G] [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module E V] (ρ : LinearRight E G V)

variable {ι : Type} (b : Basis ι E V)

def coefficients : Set E :=
  Set.range (fun t : G × ι × ι => b.repr (ρ.act t.1 (b t.2.1)) t.2.2)

variable (K)

def field := IntermediateField.adjoin K (coefficients ρ b)

theorem finite_field [Finite K] [Algebra.IsIntegral K E] [Finite G] [Finite ι] :
    Finite (field K ρ b) := by
  have : Finite (coefficients ρ b) := Set.finite_range _
  unfold field
  exact Module.finite_of_finite K

variable {K} (L : IntermediateField K E)

abbrev form := Submodule.span L (Set.range b)

theorem dimension [Fintype ι] : finrank L (form b L) = finrank E V := by
  rw [finrank_eq_card_basis (b.restrictScalars L),finrank_eq_card_basis b]

def Defined : Prop := ∀ g, ∀ v ∈ form b L, ρ.act g v ∈ form b L

theorem defined (K : Type) [Field K] [Algebra K E] : Defined ρ b (field K ρ b) := by
  let R := field K ρ b
  intro g
  change form b R ≤ (form b R).comap ((ρ.act g).restrictScalars R)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (b.mem_span_iff_repr_mem R _).mpr
  intro j
  have h : b.repr (ρ.act g (b i)) j ∈ R :=
    IntermediateField.subset_adjoin K _ ⟨(g,i,j),rfl⟩
  exact ⟨⟨_,h⟩,rfl⟩

variable (h : Defined ρ b L)

def localAction : LinearRight L G (form b L) where
  act g := ((ρ.act g).restrictScalars L).restrict (h g)
  act_one _ := Subtype.ext (ρ.act_one _)
  act_mul _ _ _ := Subtype.ext (ρ.act_mul _ _ _)

include h in
theorem same_kernel :
    (localAction ρ b L h).vectors.toPerm.ker = ρ.vectors.toPerm.ker := by
  ext g
  rw [Test.ker_iff,Test.ker_iff]
  constructor
  · intro hg
    have he : ρ.act g = LinearMap.id := b.ext fun i =>
      congrArg Subtype.val (hg ⟨b i,Submodule.subset_span (Set.mem_range_self i)⟩)
    rw [he]
    exact fun _ => rfl
  exact fun hg v => Subtype.ext (hg v.val)

end Descent
end Movement

end GI.LogSquared.Positions
end

