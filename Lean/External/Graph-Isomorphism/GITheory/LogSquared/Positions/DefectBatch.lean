module

public import GITheory.LogSquared.Positions.DefectOrders

@[expose] public section

/-!
# Complementary projections on correlated active labels and passive data
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module
namespace Discrepancy
variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V] [Group H]
    (ρ : ProjectiveRight F H V)

variable {I R : Type} [Group R] {G : I → Type} [∀ i, Group (G i)]
    (f : ∀ i, H →* G i) (passive : H →* R) (B : Finset I)

abbrev Image (G : I → Type) (B : Finset I) := ∀ i : B, G i.val

def inside : H →* Image G B := MonoidHom.pi fun i => f i.val
def outside : H →* (∀ i : {i // i ∉ B}, G i.val) × R :=
  (MonoidHom.pi (fun i : {i // i ∉ B} => f i.val)).prod passive

def Joint := ∀ x y, (∀ i, f i x = f i y) → passive x = passive y → x = y

variable {f passive} (hj : Joint f passive)

include hj in
theorem joint : Function.Injective ((inside f B).prod (outside f passive B)) := by
  intro x y h
  refine hj x y (fun i => ?_) (congrArg (fun t => t.2.2) h)
  by_cases hi : i ∈ B
  · exact congrArg (fun t => t.1 ⟨i,hi⟩) h
  · exact congrArg (fun t => t.2.1 ⟨i,hi⟩) h

omit [∀ i, Group (G i)] in
theorem image_size (u : I → ℕ) (hu : ∀ i ∈ B, Nat.card (G i) ≤ 2^u i) :
    Nat.card (Image G B) ≤ 2^(∑ i ∈ B, u i) := by
  rw [Image,Nat.card_pi,Finset.sum_subtype B (p := fun i => i ∈ B) (fun _ => Iff.rfl),
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => hu i i.property

theorem image_periods (b : I → ℕ) (hb : ∀ i ∈ B, Periods (G i) (2^b i)) :
    Periods (Image G B) (2^(∑ i ∈ B, b i)) := by
  intro x
  choose n hp hl he using fun i : B => hb i i.property (x i)
  refine ⟨∏ i, n i,Finset.prod_pos (fun i _ => hp i),?_,?_⟩
  · rw [Finset.sum_subtype B (p := fun i => i ∈ B) (fun _ => Iff.rfl),
      ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun i _ => hl i)
  · funext i
    obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [hd,Pi.pow_apply,pow_mul,he,one_pow]
    rfl

end Discrepancy
end GI.LogSquared.Positions
end

