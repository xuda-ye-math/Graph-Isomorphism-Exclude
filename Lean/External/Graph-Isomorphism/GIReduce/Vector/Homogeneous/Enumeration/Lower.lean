module

public import GIReduce.Vector.Homogeneous.Enumeration.UpperPrice

@[expose] public section

/-!
# The lifted solvable interval

The two occurrences of the upper continuation see complete fibers even
when that continuation contains diagonal wreath questions. The row
action and the factor action both ignore the hidden subgroup.
-/

namespace GI.Vector.Homogeneous.Terminal.Guarded


open GI.Faithful GI.Tables GI.Tables.Fixed GI.ChiefStep

variable {G H L : Type} [Group G] [Group H] [Group L] {d k s n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}
    {B U : Subgroup H} {ρ : RightAction H (Fin n)}
    (S : Scope R H) (p : OrbitLayer ρ U)

theorem advance (visit : Fin p.count → H → Cmd R r t (Answer H))
    (hv : ∀ a u, Guarded d μ (visit a u)) : Guarded d μ (p.advance S visit) := by
  refine matrix fun a b => ?_
  unfold OrbitLayer.align
  apply charge
  split
  · exact done _
  · exact hv _ _

variable [B.Normal] [U.Normal] [DecidablePred (· ∈ B)]
    (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (T : Transversal B U) (c : Cells H n) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ ρ.toPerm.ker)
    (ht : μ.ker.comap S.embed ≤ T.action.toPerm.ker)
    (hc : Compatible ρ (entries c)) (hv : Row.Rows (μ.ker.comap S.embed) c)

include hd hi hf ht hv in
theorem prepare (a : Fin p.count) (u : H) :
    Guarded d μ (p.prepare S r t hk T a c u) :=
  charge (matrix fun i j =>
    impose S hd hk r t hi _ (hv.constraints S p T a u hf ht i j))

include hd hi hf ht hc hv in
theorem abelian (a : Fin p.count) (u : H)
    (next : Cells H T.reps.length → Cmd R r t (Answer H))
    (hn : ∀ grid, Compatible T.action (entries grid) →
      Row.Rows (μ.ker.comap S.embed) grid → Guarded d μ (next grid)) :
    Guarded d μ (p.abelian S r t hk T a c u next) := by
  refine gather fun i => ?_
  let v := OrbitLayer.target T u i
  unfold OrbitLayer.trial
  refine bind (prepare S p r t hd hk T c hi hf ht hv a v) fun f h => post (hn _ ?_ ?_)
  · rw [p.prepare_exact S r t hk T a c v f h]
    exact p.branch_compatible T a _ v hc.ternary
  · intro j l
    rw [p.prepare_exact S r t hk T a c v f h]
    exact hv.branch S p T a v hf ht j l

include hd hi hf hc hv in
theorem abelianStage [IsMulCommutative (sectionGroup B U)]
    (hb : B ≤ ρ.toPerm.ker) (hu : μ.ker.comap S.embed ≤ U)
    (next : Solver R r t U) (hs : ∀ f, Fixed.Sound t f next)
    (hn : Row.GuardedSolver d μ S next) :
    Guarded d μ ((p.advance S (fun a u =>
      p.abelian S r t hk T a c u (next T.action T.kernel))).bind (next p.action p.kernel)) := by
  let visit := fun a u => p.abelian S r t hk T a c u (next T.action T.kernel)
  refine bind (advance S p visit fun a u =>
    abelian S p r t hd hk T c hi hf (hu.trans T.kernel) hc hv a u _ (hn _ _)) ?_
  intro f h
  have he := p.advance_exact S visit f (entries c) (fun a u =>
    p.abelian_exact S r t hk T a c u _ f hb hc (hs f _ _)) h
  refine hn _ _ _ ?_ ?_
  · rw [he]
    exact p.layer.compatible hc
  · intro i j
    rw [he]
    exact hv.layer p.layer hf i j


end GI.Vector.Homogeneous.Terminal.Guarded

namespace GI.Vector.Homogeneous.Terminal.Guarded


open GI.Faithful GI.Tables GI.Tables.Fixed GI.ChiefStep

variable {G H L : Type} [Group G] [Group H] [Group L] {d s k l : ℕ}
    {x : ImageTask d l} {R : Numbered k s G} {r : Rates} {B U : Node x}

theorem lower (D : Projection k s x.b H x.P) (S : Scope R H)
    (t : Tables.Input G) (hd : 1 ≤ d) (hk : 1 ≤ k) (T : Prefix B U)
    (hu : Group.IsSolvable U.group) (next : Row.At D R r t U)
    (μ : G →* L) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ D.project.ker)
    (hs : ∀ f, Fixed.Sound t f next) (hn : Row.GuardedSolver d μ S next) :
    Row.GuardedSolver d μ S (Row.lower D S t hk T hu next) := by
  induction T with
  | @one B U h =>
    intro n ρ hb c hc hv
    let A := D.factor (B.factor U h)
    let := A.membership S
    let := (Pull.abelian D.project D.onto).mpr (B.chief_abelian U h hu)
    have fixed := (hf.trans (D.project.ker_le_comap B.group)).trans hb
    have upper := hf.trans (D.project.ker_le_comap U.group)
    dsimp only [Row.lower]
    exact charge (abelianStage S (A.orbits ρ) r t hd hk (A.lifts S) c hi fixed hc hv
      hb upper next hs hn)
  | join low high il ih =>
    intro n ρ h c
    dsimp only [Row.lower]
    exact il _ _ (fun f => Row.lower_sound D S t hk high hu next f (hs f))
      (ih _ _ hs hn) ρ h c


end GI.Vector.Homogeneous.Terminal.Guarded
