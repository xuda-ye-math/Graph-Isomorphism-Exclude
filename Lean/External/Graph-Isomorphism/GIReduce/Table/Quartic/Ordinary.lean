module

public import GIReduce.Table.Quartic.Plans
public import GIReduce.Table.Quartic.Service

@[expose] public section

/-!
# The primitive expansion asks only ordinary intersections

The statement includes the setup, solvable prefix, induced orbit
calculations, and return to the original packet. It concerns every
occurrence in the ordered log for an arbitrary reply function.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Faithful GI.Tables.Label

variable {G H : Type} [Group G] [Group H] {d s k n m u : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G}

namespace OnlyPairs

theorem induced {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (τ : RightAction H (Fin k)) (hn : 1 ≤ n) (hp : ListedLayer p d)
    (ho : ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ u)
    (hk : ρ.toPerm.ker ≤ τ.toPerm.ker) (c : Cells H k) :
    OnlyPairs (Label.Orbit.solve S r t hd τ hn (.listed ho) hk c) := by
  refine charge (bind ?_ fun _ => impose _ _ _ _ _)
  refine fill fun i => ?_
  unfold Label.Orbit.one Label.Orbit.transitive Label.Input.solve
  apply charge
  apply charge
  apply plan
  exact AllListed.build S hp ho _ _ _ _ _

def forRows {B : Subgroup H} (next : Solver R r t B) :=
  ∀ {n : ℕ} (ρ : RightAction H (Fin n)) (h : B ≤ ρ.toPerm.ker) (c : Cells H n),
    OnlyPairs (next ρ h c)

variable {x : ImageTask d k} (D : Projection d s x.b H x.P)
    (S : Scope R H) (r : Rates) (t : Tables.Input G)

theorem above (hd : 5 ≤ d) (z : Radical.Done x (exponent d)) :
    forRows (upper D S r t hd z) := by
  intro n τ hb c
  unfold upper Labels.policy
  apply charge
  exact induced S r t (by omega) τ _ (Labels.listed hd z D) _ _ c

theorem below {r : Rates} (hd : 1 ≤ d) {B U : Node x} (T : Prefix B U)
    (hu : Group.IsSolvable U.group) (next : Prefix.At D R r t U)
    (hn : forRows next) : forRows (lower D S t hd T hu next) := by
  induction T with
  | one h =>
    intro n ρ hb c
    dsimp only [lower]
    refine charge (bind ?_ fun grid => hn _ _ grid)
    refine matrix fun i j => ?_
    unfold OrbitLayer.align
    apply charge
    split
    · exact done _
    refine gather fun l => ?_
    unfold OrbitLayer.trial
    exact bind (charge (matrix fun _ _ => impose _ _ _ _ _)) fun grid =>
      bind (hn _ _ grid) fun _ => done _
  | join low high il ih =>
    intro n ρ hb c
    dsimp only [lower]
    exact il _ _ (ih _ _ hn) _ _ c

theorem interval (hd : 5 ≤ d) (z : Radical.Done x (exponent d)) (path : Interval x z.base) :
    forRows (assemble D S r t hd z path) := by
  cases path with
  | empty h =>
    intro n ρ hb c
    exact above D S r t hd z ρ ((Subgroup.comap_mono h).trans hb) c
  | nonempty T => exact below D S t (by omega) T z.solvable _ (above D S r t hd z)

end OnlyPairs

variable (r : Rates) (hd : 5 ≤ d) (x : Residual R t 10)

theorem expand_pairs : OnlyPairs (expand r hd x) := by
  unfold expand
  apply OnlyPairs.charge
  refine OnlyPairs.bind (OnlyPairs.resize ?_) fun _ => OnlyPairs.done _
  exact OnlyPairs.interval (x := (task x).image) (task x).projection
    (Power.scope x.scope t 13) (baseRates r d) t hd _ _ x.action (task x).low_eq.le x.restricted

theorem expand_ordinary (f : Replies R (finalRates r d) t) :
    ∀ q ∈ (expand r hd x).requests f, q.val.problem.q = 1 ∧ q.val.extra = noExtra d :=
  (expand_pairs r hd x).ordinary f

end GI.Tables.Fixed.Quartic
