module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Labels.Frontier
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Cells
public import GIReduce.Table.Quartic.Terminals

@[expose] public section

/-!
# Projected safety at a listed point

Padding adds only full transporters and empty entries. Selecting a
permutation in a listed local image reuses these cells unchanged.
The cluster table returned by successful calls is safe to use as the
input to the cached subset computation.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Label GI.Tables.Fixed.Quartic

variable {G H L I J : Type} [Group G] [Group H] [Group L] {s d : ℕ}
    {R : Numbered d s G} {D M K : Subgroup H} {μ : G →* L}

def Complete (D : Subgroup H) (T : I → J → Set H) : Prop :=
  ∀ i j, Stable D (T i j)

theorem Complete.padded {T : I → J → Set H} (hv : Complete D T)
    (p : Point M K) (hf : D ≤ p.action.toPerm.ker) (A : Side H I) (B : Side H J) (x y : Fin p.size) :
    Stable D (p.padded A B T x y) := by
  unfold Point.padded
  split
  · exact hv _ _
  · intro g h hg hh
    change p.action.act x (h * g) = y
    rw [RightAction.act_mul,(p.action.ker_iff_fixed _).mp (hf hh)]
    exact hg
  exact fun _ _ hg => False.elim hg

namespace Safe

variable (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (hi : μ.ker ≤ S.embed.range) (p : Point M K) (hp : ListedLayer p.layer d)

include hi hp

theorem clusters (c : Cells H p.size) (hv : Row.Rows (μ.ker.comap S.embed) c) :
    Safe μ (p.clusterTable S r t hd c) := by
  refine matrix fun a b => ?_
  unfold Point.pair
  apply charge
  split
  · exact done _
  rw [local_listed S r t hd p hp]
  refine charge (gather fun _ => impose S hd r t hi _ ?_)
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  exact hv _ _

theorem point (hf : μ.ker.comap S.embed ≤ p.action.toPerm.ker)
    (A : Side H I) (B : Side H J) (c : Label.Grid H I J) {T : I → J → Set H}
    (hs : Label.Sound M K A B T) (ha : Agrees A B c T) (hv : Complete (μ.ker.comap S.embed) T) :
    Safe μ (p.solve S r t hd A B c) := by
  have he := p.pad_agrees S A B c T ha
  have hc := p.compatible A B T hs.rect hs.moves
  have hv' : Row.Rows (μ.ker.comap S.embed) (p.pad S A B c) := by
    unfold Row.Rows
    rw [he]
    exact hv.padded p hf A B
  refine charge (bind (clusters S r t hd hi p hp _ hv') fun f hz => ?_)
  have hpad : Compatible p.action (entries (p.pad S A B c)) := he.symm ▸ hc
  have ht := p.cluster_exact S r t hd _ f hpad hz
  have hk : μ.ker.comap S.embed ≤ p.outer.toPerm.ker := by
    intro g hg
    apply (p.outer.ker_iff_fixed _).mpr
    intro a
    obtain ⟨x,rfl⟩ := p.layer.covers a
    rw [← p.layer.respects,(p.action.ker_iff_fixed _).mp (hf hg)]
  refine frontier S r t hd hi hk (ht.symm ▸ p.layer.compatible hpad) ?_
  unfold Row.Rows
  rw [ht]
  exact hv'.layer p.layer hf

end Safe
end GI.Vector.Homogeneous.Terminal
