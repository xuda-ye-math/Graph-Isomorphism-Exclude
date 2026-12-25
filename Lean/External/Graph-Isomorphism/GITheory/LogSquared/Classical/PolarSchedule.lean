module

public import GITheory.LogSquared.Classical.PolarHit
public import GITheory.LogSquared.Classical.PolarRecursion

@[expose] public section

/-!
# A fixed sequence of planes independent of all representation matrices
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.FiniteAlgebra Natural
variable [Finite F] [Finite W]

inductive Schedule (F : Type u) [Field F] [Finite F] :
    {Z : Type u} → [AddCommGroup Z] → [Module F Z] → [Finite Z] →
    QuadraticForm F Z → Type (u+1) where
  | last {Z : Type u} [AddCommGroup Z] [Module F Z] [Finite Z] {B : QuadraticForm F Z}
      (small : finrank F Z ≤ 19) : Schedule F B
  | next {Z V : Type u} [AddCommGroup Z] [Module F Z] [Finite Z] {B : QuadraticForm F Z}
      [AddCommGroup V] [Module F V] [Finite V] {R : QuadraticForm F V}
      (A : Frame B R) (hc : Counted A) (hb : B.polarBilin.Nondegenerate)
      (hr : R.polarBilin.Nondegenerate) (hm : 20 ≤ finrank F Z)
      (D : Plane R) (tail : Schedule F D.tail) : Schedule F B

theorem schedule_of_frame {V : Type u} [AddCommGroup V] [Module F V] [Finite V]
    {R : QuadraticForm F V} (A : Frame Q R) (hc : Counted A)
    (hq : Q.polarBilin.Nondegenerate) (hr : R.polarBilin.Nondegenerate)
    (hm : 20 ≤ finrank F W)
    (ih : ∀ {Z : Type u} [AddCommGroup Z] [Module F Z] [Finite Z] (B : QuadraticForm F Z),
      B.polarBilin.Nondegenerate → finrank F Z < finrank F W → Nonempty (Schedule F B)) :
    Nonempty (Schedule F Q) := by
  have hv := hc.dim
  obtain ⟨D⟩ := plane (Levi.radical hr) (by omega)
  have he := D.dimension
  obtain ⟨t⟩ := ih D.tail (Levi.tail_nondeg D hr) (by omega)
  exact ⟨.next A hc hq hr hm D t⟩

theorem schedule (hq : Q.polarBilin.Nondegenerate) : Nonempty (Schedule F Q) := by
  generalize he : finrank F W = m
  induction m using Nat.strong_induction_on generalizing W with
  | ind m ih =>
    by_cases h : m ≤ 19
    · exact ⟨.last (by omega)⟩
    obtain ⟨P,S,T,hr,_⟩ := three_planes hq (by omega)
    refine schedule_of_frame _ (counted_triple P S T) hq hr (by omega) ?_
    intro Z _ _ _ B hb hz
    exact ih _ (by omega : finrank F Z < m) hb rfl

end GI.LogSquared.Classical.Polar
