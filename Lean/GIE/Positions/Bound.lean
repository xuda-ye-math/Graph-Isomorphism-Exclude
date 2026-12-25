module

public import GIE.Positions.Operator
public import GIE.Positions.Budget
public import Isomorphism.LogSquared.LeafRAM.Source

@[expose] public section

/-! # A single displayed operator with a small projective orbit -/

noncomputable section
namespace GIE.Positions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical
variable (x : Root)
open scoped Root

open GI.LogSquared.Alphabet
def weight := 40 + 9 * Elements.cost

theorem tally {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (2^r)^(32*r+1+9*r*k+r) * (2^r)^(4*r+2) ≤ 2^(r^2*(40+9*k)) := by
  rw [← pow_add,← pow_mul 2 r,sq r,mul_assoc r r]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  rw [mul_add r,← mul_assoc r 9,mul_comm r 9]
  omega

theorem total (main : GI.CFSG) {r : ℕ} (hr : 0 < r) (hd : x.d ≤ 2^r)
    (h : x.N.dimension ≤ 2^r) (p : ∏ i, degree x i ≤ 2^r) :
    ∃ H : Subgroup x.last.child.G, H.index ≤ 2^(r^2*weight) ∧
      ∀ g ∈ H, ∃ c : x.scalarˣ, ∀ v, operator x (x.last.child.action.act g v) =
        (c : x.scalar) • operator x v := by
  obtain ⟨H,a,t⟩ := parts x main hd h p
  obtain ⟨J,b,u⟩ := rest x h
  refine ⟨H ⊓ J,Subgroup.index_inf_le.trans ((Nat.mul_le_mul a b).trans ?_),?_⟩
  · exact tally hr Elements.cost
  · intro g hg
    exact scales x g (Sum.rec (t g hg.1) (u g hg.2))

def cost := (Root.sourceExponent + 2)^2 * weight

theorem bound (main : GI.CFSG) {b : ℕ} (hd : x.d ≤ b) (h : x.N.dimension ≤ (b+2)^2)
    {L : Type} [Group L] (S : GI.Vector.Source.Origin L x.N.action)
    (π : L →* Equiv.Perm (Fin b)) (hπ : Function.Injective π) :
    ∃ H : Subgroup x.last.child.G, H.index ≤ (Scales.mk b).P^cost ∧
      ∀ g ∈ H, ∃ c : x.scalarˣ, ∀ v, operator x (x.last.child.action.act g v) =
        (c : x.scalar) • operator x v := by
  let s := Scales.mk b
  let r := s.r * (Root.sourceExponent + 2)
  have hc : ∀ k ≤ Root.sourceExponent + 2, (b+2)^k ≤ 2^r := by
    intro k hk
    unfold r
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < b+2) hk).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)
  have h₀ : x.d ≤ 2^r := hd.trans ((by simp :
    b ≤ (b+2)^1).trans (hc 1 (by omega)))
  have h₁ : ∏ i, degree x i ≤ 2^r := (x.source_index main S π hπ).trans
    ((Nat.pow_le_pow_left (show b ≤ b+2 by omega) _).trans (hc _ (by omega)))
  have he : (Scales.mk b).P^cost = 2^(r^2*weight) := by
    change (2^(s.r^2))^cost = _
    rw [← pow_mul,cost,← mul_assoc,← mul_pow]
  rw [he]
  exact total x main (Nat.mul_pos s.r_pos (Nat.succ_pos _)) h₀ (h.trans (hc _ (by omega))) h₁

end GIE.Positions
