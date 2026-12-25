module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Series
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Upper.Copies
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Labels.Induced

@[expose] public section

/-!
# Listed row solver above the radical

The auxiliary action is built from the primitive image. Its kernel
after lifting consists precisely of elements over the radical. The
outer table runs on the original presentation at its own threshold.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G H L : Type} [Group G] [Group H] [Group L] {d k l s : ℕ}
    {x : ImageTask d l} {R : Numbered k s G}
    (D : Projection k s x.b H x.P) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (z : Radical.Done x (exponent d))

def upper : At D R r t z.base :=
  fun τ hb c =>
    .charge (((Prefix.majorant r (exponent d)).eval (Scales.mk d).P (t.measure R)) ^ 20)
      (Label.Orbit.solve S r t ((by decide : 1 ≤ 5).trans (hd.trans hk)) τ
        (Upper.positive hd z) (Upper.policy D hd z) ((Upper.kernel D hd z).le.trans hb) c)

variable (f : Replies R r t)

theorem upper_sound : Fixed.Sound t f (upper D S r t hd hk z) := by
  intro m τ hb c hc hv
  exact Label.Orbit.solve_exact S r t (by omega) τ (Upper.positive hd z)
    (Upper.policy D hd z) ((Upper.kernel D hd z).le.trans hb) c f hc hv

theorem upper_compact : Compressed t f (upper D S r t hd hk z) := by
  intro m τ hb c
  exact Label.Orbit.solve_compact S r t (by omega) τ (Upper.positive hd z)
    (Upper.policy D hd z) ((Upper.kernel D hd z).le.trans hb) c f

theorem upper_ordinary : OnlyPairs.forRows (upper D S r t hd hk z) := by
  intro m τ hb c
  unfold upper Upper.policy
  exact OnlyPairs.charge (OnlyPairs.induced S r t (by omega) τ _ (Upper.listed D hd z) _ _ c)

theorem upper_safe (μ : G →* L) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ D.project.ker) :
    SafeSolver μ S (upper D S r t hd hk z) := by
  intro m τ hb c hc hv
  unfold upper Upper.policy
  exact Safe.charge (Safe.induced S r t (by omega) τ _ (Upper.listed D hd z) _ _ c μ hi
    (hf.trans (Upper.invisible D hd z)) hc hv)

end GI.Vector.Homogeneous.Terminal.Row
