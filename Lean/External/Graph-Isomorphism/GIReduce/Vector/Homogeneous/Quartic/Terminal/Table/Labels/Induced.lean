module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Labels.Plan
public import GIReduce.Table.Label.Induced

@[expose] public section

/-!
# Projected safety of induced listed tables

The hidden subgroup fixes the auxiliary points and therefore every
row. It also preserves every input cell. These are enough to use
projected replies through all orbit computations and their final
conjunction, without any group-class assumption on the cover.
-/

namespace GI.Vector.Homogeneous.Terminal.Safe

open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G H L : Type} [Group G] [Group H] [Group L] {d s k n m u : ℕ}
    {R : Numbered d s G}

theorem transitive {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (τ : RightAction H (Fin k)) (i : Fin k) (hn : 1 ≤ n) (hp : ListedLayer p d)
    (ho : ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ u)
    (hk : ρ.toPerm.ker ≤ τ.toPerm.ker) (c : Cells H k) (μ : G →* L)
    (hi : μ.ker ≤ S.embed.range) (hf : μ.ker.comap S.embed ≤ ρ.toPerm.ker)
    (ht : ∀ j, ∃ g, τ.act i g = j) (hc : Compatible τ (entries c))
    (hv : Row.Rows (μ.ker.comap S.embed) c) :
    Safe μ (Label.Orbit.transitive S r t hd τ i hn (.listed ho) hk c) := by
  have he := Label.Orbit.distinct τ _ i S.base.generated ht
  unfold Label.Orbit.transitive Label.Input.solve
  refine charge (charge (plan S r t hd hi _ ?_ ?_ _ _ _ (T := entries c) ?_ ?_ hv))
  · exact AllListed.build S hp ho _ _ _ _ _
  · exact Preserved.build S hf ho _ _ _ _ _ le_top
  · exact ⟨he,he,Label.Orbit.common _ _ _,Label.Orbit.common _ _ _,hc.ternary,
      Label.Orbit.moves τ _ i S.base.generated ht _ hc⟩
  exact fun _ _ _ _ => rfl

theorem induced {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (τ : RightAction H (Fin k)) (hn : 1 ≤ n) (hp : ListedLayer p d)
    (ho : ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ u)
    (hk : ρ.toPerm.ker ≤ τ.toPerm.ker) (c : Cells H k) (μ : G →* L)
    (hi : μ.ker ≤ S.embed.range) (hf : μ.ker.comap S.embed ≤ ρ.toPerm.ker)
    (hc : Compatible τ (entries c)) (hv : Row.Rows (μ.ker.comap S.embed) c) :
    Safe μ (Label.Orbit.solve S r t hd τ hn (.listed ho) hk c) := by
  refine charge (bind (fill fun i => ?_) fun f hz => impose S hd r t hi _ ?_)
  · unfold Label.Orbit.one
    exact transitive S r t hd _ _ hn hp ho _ _ μ hi hf (Roster.transitive _ _ _ _ _)
      ((Label.Orbit.roster S τ i).compatible hc) (fun _ _ => hv _ _)
  intro z h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  rw [Valid,Label.Orbit.all,Collect.requests] at hz
  have hw := Label.Orbit.one_exact S r t hd τ hn (.listed ho) hk c i f hc fun q hq =>
    hz q (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hq⟩)
  rw [Label.Orbit.all,Collect.at_index _ _ _ _ (List.mem_finRange i),show _ = _ from hw]
  intro g a hg ha x hx
  rw [RightAction.act_mul,(τ.ker_iff_fixed _).mp (hk (hf ha))]
  exact hv _ _ (hg _ hx) ha

end GI.Vector.Homogeneous.Terminal.Safe
