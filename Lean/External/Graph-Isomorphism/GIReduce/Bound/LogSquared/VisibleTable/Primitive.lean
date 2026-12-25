module

public import GIReduce.Bound.LogSquared.VisibleTable.Affine

@[expose] public section

/-!
# A primitive table over an ambient action with hidden kernel
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open Series GI.ChiefStep
open Factors.FirstLayer
variable (ρ : RightAction H (Fin n)) (hp : ρ.Primitive)
    (hi : μ.ker ≤ D.embed.range) (hf : (μ.comp D.embed).ker ≤ ρ.toPerm.ker)
    (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k) (hn : n ≤ N) (M : Cells H n)

def primitive : Dialogue F c w u (Answer H) :=
  letI : Decidable (IsMulCommutative (piece D ρ hp).sub) :=
    decidable_of_iff _ (piece D ρ hp).abelian_iff
  .charge fee (if ha : IsMulCommutative (piece D ρ hp).sub then
    affine D h fee ρ hp hi hf main he r hd hk hn M ha (image D ρ).chain
  else direct D h fee ρ hp hi hf main he r hd hk hn M ha)

theorem primitive_trace (e : OneSided.Envelope R d N) :
    let Q := primitive D h fee ρ hp hi hf main he r hd hk hn M
    Q.localCost f ≤ localBound r N fee ∧
      (Q.requests f).length ≤ requestBound r N ∧ Compact s (Q.run f) ∧
        (Compatible ρ (entries M) → Row.Rows (μ.comp D.embed).ker M →
          Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  dsimp only [primitive]
  split
  · rename_i ha
    have ht := affine_trace D h fee f ρ hp hi hf main he r hd hk hn M ha (image D ρ).chain e
    exact ⟨Nat.add_le_add_left (ht.1.trans (le_max_left _ _)) fee,
      ht.2.1.trans (le_max_left _ _),ht.2.2⟩
  rename_i ha
  have ht := direct_trace D h fee f ρ hp hi hf main he r hd hk hn M ha e
  exact ⟨Nat.add_le_add_left (ht.1.trans (le_max_right _ _)) fee,
    ht.2.1.trans (le_max_right _ _),ht.2.2⟩

end GI.LogSquared.Wide.VisibleTable
end
