module

public import GITheory.Auxiliary.Radical.Section

@[expose] public section

/-!
# Existence of a shift on the original matched ring

We solve the equations on matched pairs. The signed diagonal argument
takes place on their semisimple image.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

def commutator (x : L.V) : L.matched →ₗ[F] L.V where
  toFun r := L.onLeft r x - L.onRight r x
  map_add' r t := by
    simp only [L.onLeft_add,L.onRight_add,LinearMap.add_apply]
    abel
  map_smul' c r := by
    change L.onLeft (c • r) x - L.onRight (c • r) x =
      c • (L.onLeft r x - L.onRight r x)
    rw [Algebra.smul_def c r,L.onLeft_mul,L.onRight_mul,L.scalar_left,L.scalar_right,
      mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.smul_apply,LinearMap.smul_apply,
      one_apply_eq_self,one_apply_eq_self,map_smul,smul_sub]

def linear : L.V →ₗ[F] L.matched →ₗ[F] L.V where
  toFun := L.commutator
  map_add' x y := by
    apply LinearMap.ext
    intro r
    change L.onLeft r (x+y) - L.onRight r (x+y) =
      (L.onLeft r x - L.onRight r x) + (L.onLeft r y - L.onRight r y)
    rw [map_add,map_add]
    abel
  map_smul' c x := by
    apply LinearMap.ext
    intro r
    change L.onLeft r (c • x) - L.onRight r (c • x) =
      c • (L.onLeft r x - L.onRight r x)
    rw [map_smul,map_smul,smul_sub]

namespace Section

variable {L} (s : L.Section)

def induced : L.base →+ L.V :=
  AddMonoidHom.mk' (fun c => L.delta (s.lift c)) fun a b =>
    (L.delta_eq (t := s.lift a + s.lift b)
      (by rw [s.projects,map_add,s.projects,s.projects])).trans (map_add _ _ _)

theorem at_read (r : L.matched) : s.induced (L.read r) = L.delta r :=
  L.delta_eq (s.projects _)

theorem rule : s.actions.rule s.induced := by
  intro a b
  obtain ⟨r,rfl⟩ := L.onto a
  obtain ⟨t,rfl⟩ := L.onto b
  rw [← map_mul,s.at_read,s.at_read,s.at_read,s.left_read,s.post_read]
  exact L.derivation _ _

end Section

theorem inner [Finite M] [IsSemisimpleRing L.base] : L.delta ∈ L.linear.range := by
  let s : L.Section := ⟨Function.surjInv L.onto,Function.surjInv_eq L.onto⟩
  have : Finite (W M) := Finite.of_surjective _ (bar_surjective (F := F))
  obtain ⟨w,hw⟩ := s.actions.inner s.induced s.rule
  refine ⟨w,LinearMap.ext fun r => ?_⟩
  have hh := hw (L.read r)
  change s.actions.left (L.read r) w - s.actions.post (L.read r) w = _ at hh
  rw [s.at_read,s.left_read,s.post_read] at hh
  exact hh

end Layer

end GI.Auxiliary.Radical
