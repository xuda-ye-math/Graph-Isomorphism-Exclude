module

public import GIReduce.LogSquared.Positions.TreePassiveInheritance

@[expose] public section

/-!
# Measure the retained labels on their own domain with the original threshold
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree Discrepancy
variable {I : Type} [Fintype I] [DecidableEq I] (B : Finset I) (u : I → ℕ)

def rest (i : Remaining B) := u i.val

theorem rest_sum : ∑ i, rest B u i = ∑ i ∈ Finset.univ \ B, u i := by
  exact (Finset.sum_subtype _ (p := fun i => i ∉ B) (by simp) u).symm

theorem rest_depth (M : ℕ) :
    depth (rest B u) Finset.univ M = depth u (Finset.univ \ B) M := by
  rw [depth,rest_sum,depth]

theorem rest_mass (m c₀ : ℕ) :
    mass m c₀ (rest B u) Finset.univ = mass m c₀ u (Finset.univ \ B) := by
  rw [mass,rest_sum,mass]

variable {T : I → Type} [∀ i, Group (T i)] (L : Local T)
    {H Y : Type} [Group H] (φ : H →* Full (fun i : Remaining B => T i.val) Y)

theorem restrict_bounds (w c : I → ℕ) {r a : ℕ}
    (hm : ∀ i, Nat.card (T i) ≤ 2^u i) (hp : ∀ i, Periods (T i) (2^w i))
    (hc : ∀ i, 2*w i ≤ c i) (hu : ∀ i, u i ≤ a)
    (hw : ∀ i, Module.finrank (L.E i) (L.V i) * Nat.clog 2 (Nat.card (L.E i)) ≤ r)
    (hk : Fintype.card I + 1 ≤ 2^r) :
    (∀ i : Remaining B, Nat.card (T i.val) ≤ 2^rest B u i) ∧
    (∀ i : Remaining B, Periods (T i.val) (2^rest B w i)) ∧
    (∀ i, 2*rest B w i ≤ rest B c i) ∧ (∀ i, rest B u i ≤ a) ∧
    (∀ i, (named (restrictLabels L B) φ).width i ≤ r) ∧
    Fintype.card (Remaining B) + 1 ≤ 2^r := by
  refine ⟨fun i => hm i.val,fun i => hp i.val,fun i => hc i.val,
    fun i => hu i.val,fun i => hw i.val,?_⟩
  exact (Nat.succ_le_succ (Fintype.card_le_of_injective _ Subtype.val_injective)).trans hk

end Passive

end Mixed
end GI.LogSquared.Positions
end

