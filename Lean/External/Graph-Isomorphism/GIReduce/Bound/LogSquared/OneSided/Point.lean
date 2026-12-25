module

public import GIReduce.Bound.LogSquared.OneSided.Frontier

@[expose] public section

/-!
# A terminal with short clusters and a cached outer action
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
open GI.Tables.Label
variable {M K : Subgroup H} {I J : Type}
    (bound : 1 ≤ d) (hk : d ≤ k) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 1 ≤ k) (hi : μ.ker ≤ S.embed.range) (p : Point M K)
    (hp : ∀ i, (p.children i).points.length ≤ d)

include hk hi hp in
theorem clusters (c : Cells H p.size) (hc : Rectangle (entries c))
    (hv : Row.Rows (μ.ker.comap S.embed) c) :
    SoundAt d μ (p.clusterTable S r t hd c) := by
  refine matrix fun a b => ?_
  unfold Point.pair
  apply charge
  split
  · exact done _
  rw [Point.localMatch,dite_eq_left ((hp a).trans hk)]
  exact short S r t p.layer a c _ hi hc hv _ (hp a)

include bound hk hi hp in
theorem point (hf : μ.ker.comap S.embed ≤ p.action.toPerm.ker)
    (A : Side H I) (B : Side H J) (c : Label.Grid H I J) {T : I → J → Set H}
    (hs : Label.Sound M K A B T) (ha : Agrees A B c T) (hv : Complete (μ.ker.comap S.embed) T) :
    SoundAt d μ (p.solve S r t hd A B c) := by
  have he := p.pad_agrees S A B c T ha
  have hc := p.compatible A B T hs.rect hs.moves
  have hv' : Row.Rows (μ.ker.comap S.embed) (p.pad S A B c) := by
    unfold Row.Rows
    rw [he]
    exact hv.padded p hf A B
  have hpad : Compatible p.action (entries (p.pad S A B c)) := he.symm ▸ hc
  refine charge (bind (clusters hk S r t hd hi p hp _ hpad.ternary hv') fun f hz => ?_)
  have ht := p.cluster_exact S r t hd _ f hpad hz
  have hk : μ.ker.comap S.embed ≤ p.outer.toPerm.ker := by
    intro g hg
    apply (p.outer.ker_iff_fixed _).mpr
    intro a
    obtain ⟨x,rfl⟩ := p.layer.covers a
    rw [← p.layer.respects,(p.action.ker_iff_fixed _).mp (hf hg)]
  refine frontier bound S r t hd hi hk (ht.symm ▸ p.layer.compatible hpad) ?_
  unfold Row.Rows
  rw [ht]
  exact hv'.layer p.layer hf

end GI.LogSquared.Wide.OneSided
end
