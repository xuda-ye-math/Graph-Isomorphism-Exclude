module

public import GIReduce.LogSquared.Positions.TreePassiveRoundGapVisit

@[expose] public section

/-!
# Lift a state invariant along the actual complementary descent
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable {E : Envelope Y} (main : CFSG) (S : Inputs p Y z E)
    (P : ∀ w : Instance p Y z, Task (named w.P.L w.q.incl) (perm w.q.incl) z.t → Prop)
    (I : ∀ w : Instance p Y z, S.State w → Prop)

theorem frame_valid
    (here : ∀ w hv hp s, I w s → ∀ g : Task (named w.P.L w.q.incl) (perm w.q.incl) z.t,
      z.M < w.active → g.sub.group = (S.setup w hv hp s).selected w g.c → P w g)
    (drop : ∀ w hv hp s, I w s → ∀ i hd hr hx,
      I _ (S.descend w hv hp s i hd hr hx))
    (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v)
    (start : ∀ hp, I v (s hp)) :
    ∀ e ∈ (frameRun main S v h s).log.events, e.validGap P := by
  induction v,h,s using frameRun.induct S with
  | case1 v h s hp D ih =>
    rw [frameRun.eq_1,dite_eq_left hp]
    exact Setup.validGaps _ _ P _ _ _ _ (here v h hp (s hp) (start hp))
      (fun i hd hr => ih i hd hr (drop v h hp (s hp) (start hp) i hd hr))
  | case2 v h s hp =>
    rw [frameRun.eq_1,dite_eq_right hp]
    intro e he
    exact False.elim (List.not_mem_nil he)

omit [Fact p.Prime] [Fintype Y] [DecidableEq Y] in
theorem width_without (P : Panel z) (B : Finset P.I) :
    (P.without B).widthSum ≤ P.widthSum := by
  let w := fun i => finrank (P.L.E i) (P.L.V i) * Nat.clog 2 (Nat.card (P.L.E i))
  change (∑ i, rest B w i) ≤ ∑ i, w i
  rw [rest_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Passive

end Mixed
end GI.LogSquared.Positions
end

