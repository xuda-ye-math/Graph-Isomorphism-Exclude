module

public import GITheory.LogSquared.Models.PolarTail

@[expose] public section

/-!
# A one-dimensional tail forces odd characteristic and the odd standard model
-/

namespace GI.LogSquared.Models
open Matrix Module GI.Simple.ClassicalBridge _root_.CFSG.Open
open scoped MatrixGroups
variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {Q : QuadraticForm F V}
open GI.ClassicalGroup
variable {Z : Type} [AddCommGroup Z] [Module F Z] [Finite Z] {n : ℕ}

variable (facts : PolarFacts) (hn : 20 ≤ finrank F V) (hr : Q.polarBilin.Nondegenerate)
    (h : 5 ≤ n) (R : QuadraticForm F Z) (e : Space (Fin n) F Z ≃ₗ[F] V)
    (he : ∀ x, Q (e x) = ClassicalGroup.quadratic R x)


omit [Finite F] [Finite Z] in
theorem line_value (u : (Unit → F) ≃ₗ[F] Z) (x : Unit → F) :
    R (u x) = x () ^ 2 * R (u 1) := by
  have hx : x = x () • (1 : Unit → F) := funext fun i => (mul_one _).symm
  calc
    _ = R (u (x () • (1 : Unit → F))) := congrArg (fun z => R (u z)) hx
    _ = _ := by rw [map_smul,QuadraticMap.map_smul,smul_eq_mul,pow_two]

omit [Finite F] [Finite Z] in
include hr he in
theorem line_regular (u : (Unit → F) ≃ₗ[F] Z) : (2 : F) * R (u 1) ≠ 0 := by
  let _ := Module.Finite.of_finite (R := F) (M := V)
  intro hx
  let v : Space (Fin n) F Z := (0,0,u 1)
  have hv : e v = 0 := by
    apply (polar_iff Q).mp hr
    intro y
    obtain ⟨⟨x,y,z⟩,rfl⟩ := e.surjective y
    obtain ⟨z,rfl⟩ := u.surjective z
    rw [← map_add,he,he,he]
    simp only [v,ClassicalGroup.quadratic,Prod.fst_add,Prod.snd_add,zero_add,
      zero_dotProduct,← map_add u]
    rw [line_value R u (1+z),line_value R u z,Pi.add_apply,Pi.one_apply]
    linear_combination z () * hx
  have hu : u 1 = 0 := congrArg (fun t : Space (Fin n) F Z => t.2.2)
    (e.injective (hv.trans (map_zero e).symm))
  exact one_ne_zero (u.injective (hu.trans (map_zero u).symm))

include facts hn hr h he in
theorem line_kernel (hd : finrank F Z = 1) :
    SmallCentralKernel (Central (Orthogonal.omegaGroup Q)) := by
  obtain ⟨u⟩ := tail_coordinates (J := Unit) (by simpa using hd : finrank F Z = _)
  obtain ⟨h2,ha⟩ := mul_ne_zero_iff.mp (line_regular hr R e he u)
  let _ := Fintype.ofFinite F
  have ho : Odd (Nat.card F) := by
    rw [Nat.card_eq_fintype_card,Nat.odd_iff]
    apply FiniteField.odd_card_of_char_ne_two
    intro hF
    have hz := ringChar.spec F 2
    exact h2 (by simpa using hz.mpr (by rw [hF]))
  let a := Units.mk0 (R (u 1)) ha
  intro H _ _ _ q hq hc
  refine polar_transport hn hr (StatedQuadOdd n F) ((joinTail n u a).trans e) ha ?_
    (facts.odd h h2 ho) q hq hc
  intro x
  rw [LinearEquiv.trans_apply,he,joinTail_value,line_value]
  change R (u 1) * _ + _ = R (u 1) * (_ + _)
  rw [mul_add,mul_comm _ (R (u 1))]

end GI.LogSquared.Models
