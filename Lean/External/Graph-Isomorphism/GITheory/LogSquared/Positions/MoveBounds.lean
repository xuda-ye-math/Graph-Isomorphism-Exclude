module

public import GITheory.LogSquared.Positions.MoveTransport

@[expose] public section

/-!
# Simultaneous movement on every module for a fixed group of blocks
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}
open GI.Vector.Affine GI.Abelian.Types

variable {n : ℕ} (A : Flag ρ Y n) {I : Type} [Fintype I] (B : I → Subgroup G)

variable {T : I → Type} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Group.IsPerfect (T i)] (p : Y →* ∀ i, T i) [Group.IsSolvable p.ker]
    (hp : Surjective p) [∀ i, Group.IsPerfect (B i)] (hb : ∀ i, B i ≤ Y)
    (ha : SimpleFlag ρ Y A)

open RankLayer
variable [Finite E] [Finite V] [∀ i, Finite (T i)] (main : CFSG)
    (hc : ∀ i, pureAt p i ((B i).subgroupOf Y))
    (hn : ∀ i, ¬ (B i).subgroupOf Y ≤ (coord p i).ker)
    {b : ℕ} (hs : ∀ i, ∃ s : List G, listGroup s = B i ∧ s.length ≤ b)
    (F : I → Finset I) (ht : Permutes Y B p F) (he : ∀ i, ∀ x ∈ F i, axisBits T x = axisBits T i)
include hp hb main hc hs

theorem all_blocks :
    ∑ i, amount ρ (B i) ≤ 2*b*((Nat.clog 2 (finrank E V)*exponent) * finrank E V) := by
  let _ : FiniteDimensional E V := Module.Finite.of_finite
  obtain ⟨n,A,ha⟩ := exists_flag ρ Y
  exact A.unweighted ρ Y B hb hs T (A.profiles ρ Y B p hp hb ha hc main)

include hn ht he in
theorem per_block :
    ∑ i, (F i).card * axisBits T i * amount ρ (B i) ≤
      2*b*((2*exponent)^2*4*(scale * Nat.clog 2 (Nat.card E)) * (finrank E V)^2) := by
  let _ : FiniteDimensional E V := Module.Finite.of_finite
  obtain ⟨n,A,ha⟩ := exists_flag ρ Y
  exact A.block_weight ρ Y B hb hs T (A.profiles ρ Y B p hp hb ha hc main)
    F ha (transport ρ Y A B p hp hb ha F hn ht) he

end Movement

end GI.LogSquared.Positions
end

