module

public import GIReduce.Vector.Homogeneous.Enumeration.Padding.Controlled
public import GIReduce.Vector.Homogeneous.Enumeration.Guarded
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Labels.Transitions

@[expose] public section

/-!
# Guarded traces of a mixed label table

The point solver constructs its complete padded cells first. A short
cluster then uses its diagonal question and a larger cluster checks
the listed representatives. The resulting cluster matrix is valid
input to the same cached subset recurrence.
-/

namespace GI.Vector.Homogeneous.Terminal.Guarded

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Label GI.Tables.Fixed.Quartic

variable {G H L I J : Type} [Group G] [Group H] [Group L] {s d k : ℕ}
    {R : Numbered k s G} {D M K P : Subgroup H} {μ : G →* L}

section

variable (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d) (hk : d ≤ k)
    (hi : μ.ker ≤ S.embed.range) (p : Point M K) (hp : Padding.Decisions p.layer d k)

include hi hp

theorem clusters (c : Cells H p.size)
    (hf : μ.ker.comap S.embed ≤ p.action.toPerm.ker)
    (hc : Compatible p.action (entries c)) (hv : Row.Rows (μ.ker.comap S.embed) c) :
    Guarded d μ (p.clusterTable S r t (hd.trans hk) c) := by
  refine matrix fun a b => ?_
  unfold Point.pair
  apply charge
  split
  · exact done _
  unfold Point.localMatch
  rcases hp a with hs|⟨hl,ho⟩
  · rw [dite_eq_left (hs.trans hk)]
    exact short S r t _ _ _ _ _ hs hi hf hc.ternary hv
  rw [dite_eq_right hl.not_ge,p.order_exact,ite_eq_left ho]
  refine charge (gather fun _ => impose S hd _ r t hi _ ?_)
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  exact hv _ _

theorem point (hf : μ.ker.comap S.embed ≤ p.action.toPerm.ker)
    (A : Side H I) (B : Side H J) (c : Label.Grid H I J) {T : I → J → Set H}
    (hs : Label.Sound M K A B T) (ha : Agrees A B c T) (hv : Complete (μ.ker.comap S.embed) T) :
    Guarded d μ (p.solve S r t (hd.trans hk) A B c) := by
  have he := p.pad_agrees S A B c T ha
  have hc := p.compatible A B T hs.rect hs.moves
  have hv' : Row.Rows (μ.ker.comap S.embed) (p.pad S A B c) := by
    unfold Row.Rows
    rw [he]
    exact hv.padded p hf A B
  have hpad : Compatible p.action (entries (p.pad S A B c)) := he.symm ▸ hc
  refine charge (bind (clusters S r t hd hk hi p hp _ hf hpad hv') fun f hz => ?_)
  have ht := p.cluster_exact S r t (hd.trans hk) _ f hpad hz
  have hfix : μ.ker.comap S.embed ≤ p.outer.toPerm.ker := by
    intro g hg
    apply (p.outer.ker_iff_fixed _).mpr
    intro a
    obtain ⟨x,rfl⟩ := p.layer.covers a
    rw [← p.layer.respects,(p.action.ker_iff_fixed _).mp (hf hg)]
  apply pairs hd (OnlyPairs.frontier _ _ _ _ _)
  refine Safe.frontier S r t (hd.trans hk) hi hfix (ht.symm ▸ p.layer.compatible hpad) ?_
  unfold Row.Rows
  rw [ht]
  exact hv'.layer p.layer hf

end

variable {r : Rates} {t : Tables.Input G} {A : Side H I} {B : Side H J}

omit [Group H] in
theorem tabulate [DecidableEq I] [DecidableEq J] {cell : I → J → Cmd R r t (Answer H)}
    (h : ∀ i ∈ A.rows, ∀ j ∈ B.rows, Guarded d μ (cell i j)) :
    Guarded d μ (Label.tabulate A B cell) := by
  intro f hf w hw
  rw [Label.tabulate,Query.requests_bind,Query.requests,List.append_nil,Collect.requests] at hf hw
  obtain ⟨⟨i,j⟩,hij,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨hi,hj⟩ := List.mem_product.mp hij
  exact h i hi j hj f (fun z hz =>
    hf z (List.mem_flatMap.mpr ⟨(i,j),hij,hz⟩)) w hw

variable [DecidableEq I] [DecidableEq J]

theorem plan (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d) (hk : d ≤ k)
    (hi : μ.ker ≤ S.embed.range) (D : Scheme H M K) 
    (hp : Controlled d k (μ.ker.comap S.embed) D)
    (A : Side H I) (B : Side H J) (c : Label.Grid H I J) {T : I → J → Set H}
    (hs : Label.Sound M K A B T) (ha : Agrees A B c T) (hv : Complete (μ.ker.comap S.embed) T) :
    Guarded d μ (D.run S r t (hd.trans hk) A B c) := by
  induction D generalizing I J with
  | point p => exact point S r t hd hk hi p hp.2 hp.1 A B c hs ha hv
  | @group M N K n hn low high il ih =>
    let := n.member S
    rw [Controlled] at hp
    rw [Scheme.run]
    unfold groupStep
    refine charge (bind (tabulate fun i _ j _ =>
      il hp.1 _ _ _ (hs.fiber N i j) (ha.fiber N i j) hv) fun f hf => ?_)
    refine ih hp.2 _ _ _ (hs.groups hn) ?_ (hv.grouped A B N)
    exact tabulate_exact _ _ _ f _ (fun i _ j _ => low.correct S r t (hd.trans hk) f _ _ _ _
      (hs.fiber N i j) (ha.fiber N i j)) hf
  | @refine M K P Q e child ih =>
    let := S.base.injective.decidableEq
    let := e.upper.member S
    rw [Controlled] at hp
    rw [Scheme.run]
    dsimp only [refineStep]
    apply charge
    split
    · exact done _
    refine bind (tabulate fun x hx y hy => pairs hd (OnlyPairs.impose _ _ _ _ _)
      (Safe.cell S (hd.trans hk) hi e.lower hp.1 ha hv x y
      (List.mem_product.mp hx).1 (List.mem_product.mp hy).1)) fun f hf => ?_
    have ht := tabulate_exact (A.fragments e.reps) (B.fragments e.reps)
      (e.lower.cell S r t (hd.trans hk) A B c) f (refined A B T P)
      (fun x hx y hy => e.lower.cell_exact S r t (hd.trans hk) A B c x y f T
        (ha _ (List.mem_product.mp hx).1 _ (List.mem_product.mp hy).1)) hf
    exact gather fun _ => ih hp.2 _ _ _ ((hs.fragments e).fiber Q _ _)
      (ht.fiber Q _ _) (hv.refined A B hp.1)


theorem restriction {n m b u : ℕ}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)} {p : Layer ρ σ}
    {A : Finset (Fin n)} {τ : RightAction H (Fin b)} {i : Fin b}
    (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d) (hk : d ≤ k)
    (z : Restriction τ i p A k u) (hm : Mixed p A k u) (he : z.mode = .mixed hm)
    (hp : Padding.Decisions p d k) (c : Cells H b) (μ : G →* L)
    (hi : μ.ker ≤ S.embed.range) (hf : μ.ker.comap S.embed ≤ ρ.toPerm.ker)
    (ht : ∀ j, ∃ g, τ.act i g = j) (hc : Compatible τ (entries c))
    (hv : Row.Rows (μ.ker.comap S.embed) c) :
    Guarded d μ (z.solve S r t (hd.trans hk) c) := by
  have hy := Label.Orbit.distinct τ _ i S.base.generated ht
  refine charge (charge (plan S r t hd hk hi _ ?_ _ _ _ (T := entries c) ?_ ?_ hv))
  · unfold Restriction.build
    rw [he]
    exact Controlled.build S hf hp _ _ _ _ _ hm le_top
  · exact ⟨hy,hy,Label.Orbit.common _ _ _,Label.Orbit.common _ _ _,hc.ternary,
      Label.Orbit.moves τ _ i S.base.generated ht _ hc⟩
  exact fun _ _ _ _ => rfl

end GI.Vector.Homogeneous.Terminal.Guarded
