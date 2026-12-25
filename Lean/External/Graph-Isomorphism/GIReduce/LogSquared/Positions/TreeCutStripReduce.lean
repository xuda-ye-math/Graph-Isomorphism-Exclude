module

public import GIReduce.LogSquared.Positions.TreeCutStripRaw

@[expose] public section

/-!
# The two branches of a presented matrix block use the same cyclic request family
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {K I S : Type} [Group K] [Group S] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : K →* ((∀ i, T i) × S))

variable {p : ℕ} [Fact p.Prime] [Finite K] [DecidableEq K] [Group.IsSolvable S]
    {P : Type} [Fintype P] [DecidableEq P] (D : Domain K P)
    (l : List I) (hl : ∀ i, i ∈ l) (hp : IsPGroup p f.ker)

variable {F G V : Type} [Field F] [Finite F] [CharP F p] [Algebra (ZMod p) F]
    [FiniteDimensional (ZMod p) F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [DecidableEq F]
    (z : Supply F K) (u : Supply (ZMod p) K)
    (s : Splitter F) (j : G →* K) (hj : Function.Injective j)
open scoped GI.LogSquared.Positions.Mixed.Stack
variable {R W : Type} [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (A : Strip F G V W) (v : G → (R →ₗ[F] V))
    (a : G → (End F R)ˣ) (d : G → (W →ₗ[F] R))
    (ho : RawLaws A v a d) (m n : Arrays F R W V)

def slotAffine : Affine F K (slotReply F p f) (slotPrice F p f) (finrank (ZMod p) F) := by
  have prime : Scalar f (ZMod p) (slotReply F p f) (slotPrice F p f) 1 := by
    have b : Scalar f (ZMod p) (slotReply F p f) (slotPrice F p f)
        (finrank (ZMod p) (ZMod p)) := scalarFrom D (rightSlot F p f) u
    rw [finrank_self] at b
    exact @b
  intro H U _ _ _ _ _ i hi E
  exact preparedAffine f D l hl hp (presentFrom u) prime i hi E

def reduceRaw : Plan (slotReply F p f) (slotPrice F p f) (rawLabels A v a d m n)
    (finrank (ZMod p) F * finrank F ((R × W) →ₗ[F] V)) := by
  obtain ⟨s₀,k,b⟩ := z (W := R →ₗ[F] V) j hj
  exact rename (blockPlan (normalizedStrip A v a d) (normalizedHead v a)
    (normalized_laws A v a d ho) m n j hj b s₀
    (reduceOrdinary f D l hl hp z u s j hj (coverOf A.left) m.1.range n.1.range)
    (slotAffine f D l hl hp u)) (raw_labels A v a d m n).symm

end Cut

end Mixed
end GI.LogSquared.Positions
end

