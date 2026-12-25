module

public import GIReduce.LogSquared.Positions.TreeDualMoving

@[expose] public section

/-!
# Specialization to central products of lifts of large simple factors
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

variable {G Q I : Type} [Group G] [Finite G] [Group Q] {p : G →* Q}
    {T : I → Type} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    {f : ∀ i, T i →* Q} (D : ∀ i, Lift p (f i)) {r : ℕ}

theorem lift_floor (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i)) :
    ∀ i, Family.Floor (D i).L (2^(sectionBits r)+1) :=
  fun i N _ hn => (hl i).trans_le ((D i).order N hn)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    (σ : G →* (V ≃ₗ[F] V)) (hg : (⨆ i, (D i).L) = ⊤)
    (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i))
    (hf : ∀ x, (∀ g, σ g x = x) → x = 0) (hw : Nat.card V ≤ 2^r)

include hg hl hf hw

theorem lift_unique [Fintype I] [∀ i, Group.IsPerfect (T i)]
    (hz : p.ker ≤ center G) (hc : ∀ i j, i ≠ j → ∀ x y, f i x * f j y = f j y * f i x)
    (W : Submodule (Family.algebra σ) V) (ha : IsAtom W) :
    ∃! i, (onPart σ W).comp (D i).L.subtype ≠ 1 := by
  refine unique_factor (fun i => (D i).L.subtype) σ (by simpa using hg)
    (lift_floor D hl) hf hw ?_ W ha
  intro i j hn a b
  have he := (D i).commute (D j) hz (hc i j hn)
  exact (mem_centralizer_iff.mp (he a.property) b.val b.property).symm

theorem lift_cost [IsSemisimpleModule (Family.algebra σ) V] (hi : Function.Injective σ) :
    Nat.card (center G)^r.sqrt ≤ Nat.card V ∧
    Nat.card (centralizer (σ.range : Set (V ≃ₗ[F] V)))^r.sqrt ≤ Nat.card V := by
  have he := centralizer_bound (fun i => (D i).L.subtype) σ (by simpa using hg)
    (lift_floor D hl) hf hw
  let C := centralizer (σ.range : Set (V ≃ₗ[F] V))
  let j (z : center G) : C := ⟨σ z.val,mem_centralizer_iff.mpr (by
    rintro _ ⟨g,rfl⟩
    rw [← map_mul,← map_mul,mem_center_iff.mp z.property g])⟩
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  exact ⟨(Nat.pow_le_pow_left (Nat.card_le_card_of_injective j hj) _).trans he,he⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

