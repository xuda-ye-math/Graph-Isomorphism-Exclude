module

public import GIReduce.LogSquared.Positions.TreePassiveSmall
public import GITheory.Abelian.Heavy.Normalizer.Primitive
public import GITheory.LogSquared.Positions.RankOuter

@[expose] public section

/-!
# Charge a small simple section by the square root of its order exponent
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

/-- A section with a square log-order cutoff needs just the square root
of that cutoff per dimension. Both branches apply to the same quotient. -/
theorem section_rate {D : Type} [Group D] {b q u : ℕ} (hq : 2 ≤ q)
    (hb : Family.Floor D b) (hs : b ≤ 2^(u^2)) :
    Family.Rate D q u b := by
  intro N hn hne m _ hm
  rcases le_total m u with h|h
  · exact (hb N hne).trans (hm.trans (Nat.pow_le_pow_right (by omega)
      (by rw [pow_two]; exact Nat.mul_le_mul_left m h)))
  · exact hs.trans ((Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by omega)
      (by rw [pow_two]; exact Nat.mul_le_mul_right u h)))

theorem component_section {C Q T : Type} [Group C] [Group Q] [Group T]
    {p : C →* Q} {f : T →* Q} (D : Lift p f) : IsSection C T :=
  ⟨D.L,D.proj,D.onto⟩

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {I : Type} [Fintype I] {G : I → Type} [∀ i, Group (G i)]
    [∀ i, Group.IsPerfect (G i)] {b : I → ℕ} {u : ℕ}

theorem component_product (f : ∀ i, G i →* (V ≃ₗ[F] V))
    (ha : Family.Active Finset.univ f) (hc : Family.Commuting Finset.univ f)
    (hb : ∀ i, Family.Floor (G i) (b i)) (hs : ∀ i, b i ≤ 2^(u^2)) :
    ∏ i, b i ≤ Nat.card V ^ (2*u) :=
  Family.product_card (fun i => section_rate (q := Nat.card F) Finite.one_lt_card
    (hb i) (hs i)) V Finset.univ f ha hc

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

