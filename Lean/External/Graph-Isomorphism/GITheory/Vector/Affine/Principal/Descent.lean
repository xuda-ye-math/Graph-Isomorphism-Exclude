module

public import GITheory.Vector.Affine.Principal.FieldAction
public import GITheory.Vector.Affine.Principal.Characters

@[expose] public section

/-!
# Descent for the endomorphism field

Let D be a normalized subfield containing the entire commutant of G,
and H the kernel on D. For every H-intertwiner T the weighted sums
of its conjugates lie in the G-commutant. Independence of the field
automorphisms then isolates T itself modulo D.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

variable {D : Subalgebra F (End F V)} (hd : ρ.Normalizes D)

theorem same_conjugate (T : End F V) (ht : T ∈ ρ.intertwiners (ρ.fieldAction hd).ker)
    (g k : G) (h : ρ.fieldAction hd g = ρ.fieldAction hd k) :
    ρ.onEnd.act g⁻¹ T = ρ.onEnd.act k⁻¹ T := by
  have hm : g⁻¹*k ∈ (ρ.fieldAction hd).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  have he := (ρ.intertwiners_iff _ _).mp ht _ hm
  rw [ρ.onEnd.act_mul] at he
  exact ((ρ.onEnd.vectors.act_eq_iff _ _ k).mp he).symm

theorem descent [Finite G] (hD : IsField D) (hE : ρ.intertwiners ⊤ ≤ D) :
    ρ.intertwiners (ρ.fieldAction hd).ker = D := by
  classical
  refine le_antisymm ?_ (fun T ht => (ρ.intertwiners_iff _ _).mpr
    (fun g hg => (ρ.fieldAction_ker hd g).mp hg T ht))
  intro T ht
  let q := ρ.fieldAction hd
  let R := q.range
  have : Finite R := Finite.of_surjective q.rangeRestrict q.rangeRestrict_surjective
  let _ := Fintype.ofFinite R
  choose r hr using q.rangeRestrict_surjective
  have hh (i : R) : ρ.fieldAction hd (r i) = i.val := congrArg Subtype.val (hr i)
  let u (i : R) := ρ.onEnd.act (r i)⁻¹ T
  let σ (i : R) := i.val
  have hs (a : D) : (∑ i : R, (σ i a).val * u i) ∈ D := by
    let b := a.val * T
    have hb : b ∈ ρ.intertwiners q.ker :=
      (ρ.intertwiners q.ker).mul_mem ((ρ.intertwiners_iff _ _).mpr
        fun g hg => (ρ.fieldAction_ker hd g).mp hg a.val a.property) ht
    have he (i : R) : (σ i a).val * u i = ρ.onEnd.act (r i)⁻¹ b := by
      dsimp only [σ,u,b]
      rw [← hh,ρ.fieldAction_apply,ρ.onEnd_eq,ρ.onEnd_eq,ρ.onEnd_eq,map_mul]
    simp only [he]
    apply hE
    apply (ρ.intertwiners_iff _ _).mpr
    intro g _
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (q.rangeRestrict g⁻¹)) _ _ ?_
    intro i
    change ρ.onEnd.act g (ρ.onEnd.act (r i)⁻¹ b) =
      ρ.onEnd.act (r (q.rangeRestrict g⁻¹ * i))⁻¹ b
    rw [← ρ.onEnd.act_mul,show (r i)⁻¹ * g = (g⁻¹ * r i)⁻¹ by rw [mul_inv_rev,inv_inv]]
    apply ρ.same_conjugate hd b hb
    rw [map_mul,hh,hh]
    rfl
  have hc := GI.Vector.Affine.Slots.coefficient D hD σ Subtype.val_injective
    Finset.univ (1 : R) (Finset.mem_univ _) u hs
  have hu : u 1 = T := by
    have hm : (r 1)⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker,map_inv,show q (r 1) = 1 from hh 1,inv_one]
    exact (ρ.intertwiners_iff _ _).mp ht _ hm
  exact hu ▸ hc

end GI.FiniteAlgebra.LinearRight
