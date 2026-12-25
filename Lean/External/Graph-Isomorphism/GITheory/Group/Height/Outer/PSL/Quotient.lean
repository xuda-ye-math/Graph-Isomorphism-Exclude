module

public import GITheory.Group.Height.Outer.PSL.Field.Graph
public import GITheory.Group.Height.Outer.PSL.Normalizer.Image
public import GITheory.Group.Height.Outer.PSL.Star.Normalize
public import GITheory.Group.Simple.Outer

@[expose] public section

/-!
# Outer classes of projective special linear groups

Modulo inner automorphisms every automorphism is represented by an
element of the coordinate stabilizer, optionally followed by inverse
transpose. The general linear change of basis loses only a diagonal
factor when the inner factor is removed.
-/

noncomputable section

namespace GI.Height.OuterBudget.Projective

open GI.Simple
open scoped MatrixGroups

variable {n : ℕ} {F : Type*} [Field F] [Finite F]

def project (n : ℕ) (F : Type*) [Field F] [Finite F] :
    stabilizer n F →* Outer PSL(n+3,F) :=
  (QuotientGroup.mk' (inner PSL(n+3,F))).comp (stabilizer n F).subtype

def twist (n : ℕ) (F : Type*) [Field F] : Outer PSL(n+3,F) :=
  QuotientGroup.mk' (inner PSL(n+3,F)) graph

omit [Finite F] in
theorem twist_sq (n : ℕ) (F : Type*) [Field F] : twist n F * twist n F = 1 := by
  rw [twist,← map_mul,graph_sq,map_one]

theorem twist_swap (e : stabilizer n F) :
    twist n F * project n F e = project n F (reverseRoots e) * twist n F := by
  let p := QuotientGroup.mk' (inner PSL(n+3,F))
  change p graph * p e.val = p (reverseRoots e).val * p graph
  rw [← map_mul,← map_mul,graph_swap]

theorem adjust {g : GL (Fin (n+3)) F} {a : MulAut PSL(n+3,F)}
    (h : Preserves (glConj g * a)) :
    ∃ e, QuotientGroup.mk' (inner PSL(n+3,F)) a = project n F e := by
  obtain ⟨x,f,hf,hx⟩ := glConj_factor g
  let p := QuotientGroup.mk' (inner PSL(n+3,F))
  refine ⟨(⟨f,hf⟩ : stabilizer n F)⁻¹ * ⟨glConj g * a,h⟩,?_⟩
  change p a = p (f⁻¹ * (glConj g * a))
  have hp : p (MulAut.conj x) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  rw [hx,map_mul,map_mul,map_mul,hp,one_mul,map_inv,inv_mul_cancel_left]

theorem outer_cases (x : Outer PSL(n+3,F)) :
    ∃ e, x = project n F e ∨ x = project n F e * twist n F := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (inner PSL(n+3,F)) x
  obtain ⟨g,ha|ha⟩ := normalize a
  · obtain ⟨e,he⟩ := adjust ha
    exact ⟨e,Or.inl he⟩
  rw [mul_assoc] at ha
  obtain ⟨e,he⟩ := adjust ha
  refine ⟨e,Or.inr ?_⟩
  rw [← he,map_mul,twist,mul_assoc,← map_mul,graph_sq,map_one,mul_one]

end GI.Height.OuterBudget.Projective
