module

public import GITheory.LogSquared.Models.PolarBinary

@[expose] public section

/-!
# The uniform kernel bound for every high-dimensional nonsingular polar form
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


include facts hn hr h he in
theorem minus_kernel (hd : finrank F Z = 2) (anis : ∀ z : Z, R z = 0 → z = 0) :
    SmallCentralKernel (Central (Orthogonal.omegaGroup Q)) := by
  obtain ⟨u⟩ := tail_coordinates (J := Fin 2) (by simpa using hd : finrank F Z = _)
  obtain ⟨a,b,c,ha,hbc,hv⟩ := binary_value R u anis
  intro H _ _ _ q hq hc
  refine polar_transport hn hr (StatedQuadMinus (n+1) F b c)
    ((joinTail n u (Units.mk0 a ha)).trans e) ha ?_ (facts.minus (by omega) hbc) q hq hc
  intro x
  rw [LinearEquiv.trans_apply,he,joinTail_value,hv]
  change a * (∑ i, x (.inl i) * x (.inr (.inl i))) + _ = a *
    ((∑ i, x (.inl i) * x (.inr (.inl i))) + x (.inr (.inr 0)) ^ 2 +
      b * x (.inr (.inr 0)) * x (.inr (.inr 1)) + c * x (.inr (.inr 1)) ^ 2)
  ring

include facts hn hr in
theorem polar_kernel : SmallCentralKernel (Central (Orthogonal.omegaGroup Q)) := by
  let d := (finrank F V - 1)/2
  have hd : 5 ≤ d := by unfold d; omega
  obtain ⟨W,_,_,_,S,g,hs,hm,hg⟩ :=
    Orthogonal.split (Height.OuterBudget.Quad.Levi.radical hr) d (by unfold d; omega)
  intro H _ _ _ q hq hc
  rcases (show finrank F W = 1 ∨ finrank F W = 2 by unfold d at hm; omega) with hw|hw
  · exact line_kernel facts hn hr hd S g hg hw q hq hc
  by_cases hz : ∀ z, S z = 0 → z = 0
  · exact minus_kernel facts hn hr hd S g hg hw hz q hq hc
  push Not at hz
  obtain ⟨x,hx,hne⟩ := hz
  obtain ⟨P⟩ := Orthogonal.plane_of_isotropic hs hne hx
  exact split_kernel facts hn hr hd S g hg hw P q hq hc

end GI.LogSquared.Models
