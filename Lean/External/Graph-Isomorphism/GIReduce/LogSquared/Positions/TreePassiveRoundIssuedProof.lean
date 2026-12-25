module

public import GIReduce.LogSquared.Positions.TreePassiveRoundIssuedWeight

@[expose] public section

/-!
# Every positive screened request enters the next certified history
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable {K : PanelKit p} {v : Instance p Y z}
    {g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t}
    (ht : 0 < t) (go : RoundSolver (panelEncoding p ℓ) (pairRate 1) t W (j+1))
    (m : History p ℓ t W (j+1)) (u : Visit K ℓ t W j a v g)

variable {d E : ℕ}

theorem Visit.issued_recorded (ih : m.Paid K.main k)
    (hw : v.P.widthSum ≤ b) (hr : z.r ≤ d) (hc : AllowsChanges (k+1) a b d E q)
    (x : Census) (hx : x ∈ u.issued ht go m q) : Recorded K.main E k x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  let L := u.change.step.next i
  have hp : 0 < L.child.d := u.change.step.pruned_positive _ i hi
  have hs := u.change.scale i
  have hwidth := (u.change.width i).trans (Nat.mul_le_mul_left _ hw)
  have hrad := (u.change.radius i).trans (Nat.mul_le_mul_left _ hr)
  have harea := (u.change.area i).trans
    ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)) hw).trans hc.2.1)
  exact ih L.child L.solvable L.bases L.code
    (L.change.advance u.input L.child.P K.main u.gap u.round (L.threshold.trans u.round.1))
    (L.change.finalSize u.input L.child.P K.main u.gap u.round ht)
    hp hs hwidth hrad harea hc.2.2

theorem event_bounds (K : PanelKit p) (e : Event p Y z)
    (hv : e.validGap (Reached K ℓ t W j a b)) (ih : m.Paid K.main k)
    (hr : z.r ≤ d) (hc : AllowsChanges (k+1) a b d E q) :
    let N : Changes p Y z := issuedAt ht go m K a q
    ((e.next (changes N)).map Levels.Bill.weight).sum ≤ 2^E * e.atNode.weight 0 ∧
    (∀ x ∈ e.children N, 2*x.mass ≤ q) ∧
    (∀ x ∈ e.children N, Recorded K.main E k x) := by
  intro N
  rw [Event.bills,List.map_map]
  cases e with
  | enter | terminal => exact ⟨Nat.zero_le _,by simp [Event.children],by simp [Event.children]⟩
  | residual w f =>
    obtain ⟨u,hw⟩ := hv
    change Visit K ℓ t W j a w f at u
    change ((N w f).map Census.weight).sum ≤ 2^E * w.weight 0 ∧
      (∀ x ∈ N w f, 2*x.mass ≤ q) ∧ (∀ x ∈ N w f, Recorded K.main E k x)
    dsimp only [N]
    rw [u.issued_eq ht go m]
    exact ⟨u.issued_weight ht go m hw hc,u.issued_half ht go m,
      u.issued_recorded ht go m ih hw hr hc⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

