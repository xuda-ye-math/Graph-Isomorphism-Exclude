module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLeafCharge

@[expose] public section

/-!
# Transfer the terminal enumeration count through every requested product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable (K : PanelKit p) (ht : 0 < t)
    (go : RoundSolver (panelEncoding p ℓ) (pairRate 1) t W (j+1))
    (m : History p ℓ t W (j+1))
    (n : History p ℓ t W (j+1)) {d H : ℕ}

variable (ih : History.Dominated k H m n)
    {v : Instance p Y z} {g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t}
    (u : Visit K ℓ t W j a v g)

include ih in
theorem Visit.leaf_bound (hw : v.P.widthSum ≤ b) (hr : z.r ≤ d) (hc : Scans (k+1) b d H) :
    ((u.issued ht go m q).flatMap Census.dimensions).length ≤
      2^H * ((u.issued ht go n q).flatMap Census.dimensions).length := by
  rw [Visit.issued,Visit.issued,List.flatMap_map,List.flatMap_map,List.length_flatMap,
    List.length_flatMap,← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro i _
  let L := u.change.step.next i
  have hw' := (u.change.width i).trans (Nat.mul_le_mul_left _ hw)
  have hr' := (u.change.radius i).trans (Nat.mul_le_mul_left _ hr)
  have hm : L.limits.M ≤ H := (Nat.le_add_right _ _).trans ((u.change.scan i).trans
    ((Nat.mul_le_mul_left _ (Nat.add_le_add hw (Nat.pow_le_pow_left hr 2))).trans hc.1))
  exact ih L.child L.solvable L.bases L.code
    (L.change.advance u.input L.child.P K.main u.gap u.round (L.threshold.trans u.round.1))
    (L.change.finalSize u.input L.child.P K.main u.gap u.round ht)
    (u.change.scale i) hw' hr' hm hc.2

include ih in
theorem transfer_leaf (e : Event p Y z) (hv : e.validGap (Reached K ℓ t W j a b))
    (hr : z.r ≤ d) (hc : Scans (k+1) b d H) :
    (e.terminalDims (issuedAt ht go m K a q)).length + 2^H * e.entries ≤
      e.leaves + 2^H * (e.dims (issuedAt ht go n K a q)).length := by
  cases e with
  | enter | terminal => simp [Event.terminalDims,Event.entries,Event.dims,Event.leaves]
  | residual w f =>
    obtain ⟨u,hw⟩ := hv
    change Visit K ℓ t W j a w f at u
    simp only [Event.terminalDims,Event.entries,Event.dims,Event.leaves,
      mul_zero,add_zero,zero_add,u.issued_eq ht go m,u.issued_eq ht go n]
    exact u.leaf_bound K ht go m n ih hw hr hc

end Passive

end Mixed
end GI.LogSquared.Positions
end

