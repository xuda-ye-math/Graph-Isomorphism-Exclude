module

public import GIReduce.LogSquared.Positions.TreeCutSlots

@[expose] public section

/-!
# Ordinary subspace comparison with both scalar branches reduced to priced cyclic jobs
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
section
variable {K I S : Type} [Group K] [Group S] {T : I → Type} [∀ i, Group (T i)]
    (f : K →* ((∀ i, T i) × S)) {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Finite F] [Algebra (ZMod p) F]

theorem slot_descends (i : Slot F p f) : Passive.descends (slotTask F p f i) f :=
  slot_scalar F p f i

theorem slots_used {H : Type} [Group H] {A : Set H} {d : ℕ}
    (x : Plan (slotReply F p f) (slotPrice F p f) A d) (r : ∀ i, slotReply F p f i) :
    (x.program.requests r).length ≤ d := by
  refine le_trans ?_ (x.bound r)
  generalize x.program.requests r = qs
  induction qs with
  | nil => exact le_rfl
  | cons i t ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,Nat.add_comm]
    exact Nat.add_le_add (slot_pos F p f i) ih

end

variable {K I S : Type} [Group K] [Group S] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : K →* ((∀ i, T i) × S))

variable {p : ℕ} [Fact p.Prime] [Finite K] [DecidableEq K] [Group.IsSolvable S]
    {P : Type} [Fintype P] [DecidableEq P] (D : Domain K P)
    (l : List I) (hl : ∀ i, i ∈ l) (hp : IsPGroup p f.ker)
    {Q : Type} {R : Q → Type} {fee : Q → ℕ}

variable {F G V : Type} [Field F] [Finite F] [CharP F p] [Algebra (ZMod p) F]
    [FiniteDimensional (ZMod p) F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]

variable [DecidableEq F] (z : Supply F K) (u : Supply (ZMod p) K)

def reduceOrdinary (s : Splitter F) (j : G →* K) (hj : Function.Injective j)
    (U : Blocks.Sections.Cover F F G V) (X Y : Submodule F V) :
    Plan (slotReply F p f) (slotPrice F p f) (labels U X Y) (charge (finrank (ZMod p) F) X) := by
  have prime : Scalar f (ZMod p) (slotReply F p f) (slotPrice F p f) 1 := by
    have a : Scalar f (ZMod p) (slotReply F p f) (slotPrice F p f)
        (finrank (ZMod p) (ZMod p)) := scalarFrom D (rightSlot F p f) u
    rw [finrank_self] at a
    exact @a
  exact preparedOrdinary f D l hl hp (presentFrom u) prime s
    (scalarFrom D (leftSlot F p f) z) j hj U X Y

end Cut

end Mixed
end GI.LogSquared.Positions
end

