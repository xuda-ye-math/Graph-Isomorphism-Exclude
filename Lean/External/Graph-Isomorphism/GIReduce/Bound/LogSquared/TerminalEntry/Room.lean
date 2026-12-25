module

public import GIReduce.Bound.LogSquared.TerminalEntry.Base

@[expose] public section

/-!
# All alternating labels share the terminal top and its index
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
variable {G L H B : Type} [Group G] [Group L] [Group H] [Group B]
    {s k : ℕ} {D : Numbered k s G} {μ : G →* L} (T : Terminal.Hint d D μ)
    (Z : LocalBase d) (i : H →* G) (ρ : H →* Z.group) {ν : H →* B}
    (hk : ν.ker = (μ.comp i).ker ⊓ ρ.ker)
    {n : ℕ} (U : Focused.Early.Space R c l t n e)
    (hn : 16 ≤ n) (hs : s^2 ≤ n) (hz : Z.degree ≤ Labels.allowance d n)
    (ht : Nat.clog 2 (Nat.card T.top.cover.denote) ≤
      R.scale*c.ambient.eval (d+2) (Nat.clog 2 j.measure+1))
    (hx : R.topLog = 0 → T.top.logIndex ≤ (d+2+Nat.clog 2 j.measure)^c.index)

include U hn hs hz ht hx in
theorem fits : Room R c l (base T Z i ρ hk l) (2*n) (width d l) := by
  have hp := Nat.le_mul_of_pos_left n (by decide : 0 < 2)
  have h₁ := (Nat.le_self_pow (by decide : 2 ≠ 0) s).trans hs
  have h₂ := (Nat.pow_le_pow_left hz 2).trans U.square
  have h₃ := (Nat.le_self_pow (by decide : 2 ≠ 0) Z.degree).trans h₂
  have short (a : List G) : (Terminal.Hint.compress D a).length ≤ 2*n :=
    (Terminal.Hint.length D a).trans (hs.trans hp)
  refine ⟨le_rfl,hn.trans hp,?_,?_,U.width.trans hp,short D.gens,short T.relations,
    short T.lifts,(Labels.numbered Z).reduced_bound.trans (h₂.trans hp),U.bits,ht,?_,hx⟩
  · change s+1 ≤ 2*n
    omega
  · change Z.degree+1 ≤ 2*n
    omega
  · apply le_trans _ U.base
    change Z.degree+1 ≤ _
    omega

set_option maxHeartbeats 600000 in
theorem free {n b : ℕ} {C : Base d (width d l) ν}
    (h : Room R c l C n b) (hg : GammaHat d B) : (h.port hg).NoSurcharge where
  star := by
    intro X inst i k s n m A α σ p a M v y hy hw hf rels hr f
    change ((h.pull i).step A p a M v y hy hg hf hw rels).localCost f = 0
    unfold Room.step
    split <;> rfl
  common := by
    intro X inst i k s A rels hr x y f
    change ((h.pull i).meet A rels x y).localCost f = 0
    cases x <;> cases y <;> rfl

end GI.LogSquared.Wide.TerminalEntry
end
