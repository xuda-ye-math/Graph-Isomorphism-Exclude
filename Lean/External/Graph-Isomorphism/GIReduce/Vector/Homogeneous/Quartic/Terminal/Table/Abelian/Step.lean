module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Cells
public import GIReduce.Table.Fixed.Correct

@[expose] public section

/-!
# Projected replies in a single abelian step

The preparation queries use complete operands. Once these replies are
valid, exactness identifies the prepared grid with the conjugation table.
The same reasoning after all alignments identifies the next grid with
the parent table. Both invocations of the continuation therefore see
compatible tables containing complete fibers.
-/

namespace GI.Vector.Homogeneous.Terminal.Safe

open GI.Faithful GI.Tables GI.Tables.Fixed GI.ChiefStep

variable {G H L : Type} [Group G] [Group H] [Group L] {k s n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}
    {B U : Subgroup H} {ρ : RightAction H (Fin n)}
    (S : Scope R H) (p : OrbitLayer ρ U)

theorem advance (visit : Fin p.count → H → Cmd R r t (Answer H))
    (hv : ∀ a u, Safe μ (visit a u)) : Safe μ (p.advance S visit) := by
  refine matrix fun a b => ?_
  unfold OrbitLayer.align
  apply charge
  split
  · exact done _
  · exact hv _ _

variable [B.Normal] [U.Normal] [DecidablePred (· ∈ B)]
    (r : Rates) (t : Tables.Input G) (hk : 1 ≤ k)
    (T : Transversal B U) (c : Cells H n) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ ρ.toPerm.ker)
    (ht : μ.ker.comap S.embed ≤ T.action.toPerm.ker)
    (hc : Compatible ρ (entries c)) (hv : Row.Rows (μ.ker.comap S.embed) c)

include hi hf ht hv in
theorem prepare (a : Fin p.count) (u : H) :
    Safe μ (p.prepare S r t hk T a c u) :=
  charge (matrix fun i j =>
    impose S hk r t hi _ (hv.constraints S p T a u hf ht i j))

include hi hf ht hc hv in
theorem abelian (a : Fin p.count) (u : H)
    (next : Cells H T.reps.length → Cmd R r t (Answer H))
    (hn : ∀ grid, Compatible T.action (entries grid) →
      Row.Rows (μ.ker.comap S.embed) grid → Safe μ (next grid)) :
    Safe μ (p.abelian S r t hk T a c u next) := by
  refine gather fun i => ?_
  let v := OrbitLayer.target T u i
  unfold OrbitLayer.trial
  refine bind (prepare S p r t hk T c hi hf ht hv a v) fun f h => post (hn _ ?_ ?_)
  · rw [p.prepare_exact S r t hk T a c v f h]
    exact p.branch_compatible T a _ v hc.ternary
  · intro j l
    rw [p.prepare_exact S r t hk T a c v f h]
    exact hv.branch S p T a v hf ht j l

include hi hf hc hv in
theorem abelianStage [IsMulCommutative (sectionGroup B U)]
    (hb : B ≤ ρ.toPerm.ker) (hu : μ.ker.comap S.embed ≤ U)
    (next : Solver R r t U) (hs : ∀ f, Fixed.Sound t f next)
    (hn : Row.SafeSolver μ S next) :
    Safe μ ((p.advance S (fun a u =>
      p.abelian S r t hk T a c u (next T.action T.kernel))).bind (next p.action p.kernel)) := by
  let visit := fun a u => p.abelian S r t hk T a c u (next T.action T.kernel)
  refine bind (advance S p visit fun a u =>
    abelian S p r t hk T c hi hf (hu.trans T.kernel) hc hv a u _ (hn _ _)) ?_
  intro f h
  have he := p.advance_exact S visit f (entries c) (fun a u =>
    p.abelian_exact S r t hk T a c u _ f hb hc (hs f _ _)) h
  refine hn _ _ _ ?_ ?_
  · rw [he]
    exact p.layer.compatible hc
  · intro i j
    rw [he]
    exact hv.layer p.layer hf i j

end GI.Vector.Homogeneous.Terminal.Safe
