module

public import GIReduce.Vector.Homogeneous.Enumeration.Padding.Marked

@[expose] public section

/-!
# Safety of the mixed label recursion

The hidden subgroup fixes every point and each subset used for
restriction. At a terminal, the unchanged layer still routes either to
a true-degree short block or to a permutation list. Both properties
survive index-one refinements and recursive bisections.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {d s k n m W u a b c : ℕ}
    {R : Numbered k s G} {M K P Q T J : Subgroup H}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {A B : Finset (Fin n)} {p : Layer ρ σ}

def Controlled (d k : ℕ) (J : Subgroup H) : {M K : Subgroup H} → Scheme H M K → Prop
  | _, _, .point q => J ≤ q.action.toPerm.ker ∧ Padding.Decisions q.layer d k
  | _, _, .group _ _ lo hi => Controlled d k J lo ∧ Controlled d k J hi
  | _, _, .refine (P := P) _ child => J ≤ P ∧ Controlled d k J child

namespace Controlled

private theorem cast_size {a' : ℕ} {z : Built M K k W a b} {h : a = a'}
    (hz : Controlled d k J z.plan) :
    Controlled d k J (cast (congrArg (fun v => Built M K k W v b) h) z).plan := by
  cases h
  exact hz

private theorem cast_groups {z : Built P Q k W a b} {hm : P = M} {hk : Q = K}
    (hz : Controlled d k J z.plan) :
    Controlled d k J (cast (congrArg₂ (fun U V => Built U V k W a b) hm hk) z).plan := by
  cases hm
  cases hk
  exact hz

private theorem refine {e : Refinement M K P Q} {hp : e.lower.gens.length ≤ W}
    {hq : e.upper.gens.length ≤ W} {hi : e.reps.length ≤ W} {he : P = M → Q = K}
    {child : Built P Q k W a b} {hb : e.reps.length * b ≤ c}
    (hj : J ≤ P) (h : Controlled d k J child.plan) :
    Controlled d k J (Built.refine e hp hq hi he child hb).plan := by
  unfold Built.refine
  split
  · exact ⟨hj,h⟩
  rename_i ht
  have hm := e.valid.eq_of_one ht
  exact cast_groups (hm := hm) (hk := he hm) h

private theorem partition {S : Scope R H} {z : Label.Input ρ A M K T}
    {hs : s ^ 2 ≤ W} {hb : B ⊆ A}
    {low : Built M (middle ρ B M T) k W (A \ B).card b}
    {high : Built (middle ρ B M T) K k W B.card b}
    (hl : Controlled d k J low.plan) (hr : Controlled d k J high.plan) :
    Controlled d k J (z.partition S hs hb low high).plan := by
  unfold Label.Input.partition
  apply cast_size (h := show (A \ B).card + B.card = A.card by
    rw [Finset.card_sdiff_of_subset hb,Nat.sub_add_cancel (Finset.card_le_card hb)])
  exact ⟨hl,hr⟩

variable (S : Scope R H) (hf : J ≤ ρ.toPerm.ker) (h : Limits p s k W)
    (hu : 2 ^ u ≤ W) (hd : Padding.Decisions p d k)
    (z : Label.Input ρ A M K T) (ha : 1 ≤ A.card)

include hf

private theorem points (C : Finset (Fin n)) : J ≤ ρ.atPoints C := by
  intro g hg
  exact (ρ.mem_atPoints _ _).mpr fun x _ => (ρ.ker_iff_fixed _).mp (hf hg) x

include hd in
theorem fixed (hm : M ≤ ρ.atPoints A) : Controlled d k J (z.fixed S p h ha hm).plan := by
  induction A, M, K, T, z, ha, hm using Label.Input.fixed.induct S p h with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.fixed,dite_eq_left hs]
    exact ⟨hf,hd⟩
  | case2 _ _ _ _ _ _ _ hs _ _ _ _ _ il ih =>
    rw [Label.Input.fixed,dite_eq_right hs]
    exact partition il ih

include hd

theorem bisect (hw : 2 ^ A.card ≤ W) (ht : J ≤ T) :
    Controlled d k J (z.points S p h ha hw).plan := by
  induction A, M, K, T, z, ha, hw using Label.Input.points.induct S p h with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.points,dite_eq_left hs]
    exact ⟨hf,hd⟩
  | case2 A _ _ _ z _ _ hs _ _ _ _ _ _ _ _ il ih =>
    rw [Label.Input.points,dite_eq_right hs]
    dsimp only [Label.Input.step]
    apply refine
    · exact le_inf ((le_inf ht (points hf A)).trans z.domain.lower)
        (preserves_of_fixed (points hf _))
    apply partition
    · exact il (le_inf ht (points hf _))
    exact ih ht

variable (hm : Mixed p B k u)

theorem piece (hab : A ⊆ B) (hr : (A.image p.parent).card ≤ 1) (ht : J ≤ T) :
    Controlled d k J (Mixed.localPlan S hm h hu z ha hab hr).plan := by
  unfold Mixed.localPlan
  split
  · exact bisect S hf h hd _ _ _ ht
  dsimp only [Label.Input.step]
  apply refine
  · rw [tuple_fixed]
    exact le_inf ((le_inf ht (points hf A)).trans z.domain.lower) (points hf A)
  exact fixed S hf h hd _ _ _

theorem clusters (hab : A ⊆ B) (ht : J ≤ T) :
    Controlled d k J (z.clustersOn S p h (Mixed.localPlan S hm h hu) ha hab).plan := by
  induction A, M, K, T, z, ha, hab using Label.Input.clustersOn.induct S p h
    (B := B) (Mixed.localPlan S hm h hu) with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.clustersOn,dite_eq_left hs]
    exact piece S hf h hu hd _ _ hm _ _ ht
  | case2 A _ _ _ z _ _ hs _ _ j _ _ _ _ _ _ _ _ il ih =>
    rw [Label.Input.clustersOn,dite_eq_right hs]
    dsimp only [Label.Input.step]
    apply refine
    · have hc := le_inf ht (points hf A)
      exact le_inf (hc.trans z.domain.lower) (hc.trans (stabilizes_image p j.sub))
    apply partition
    · exact il (le_inf ht (points hf _))
    exact ih ht

theorem build (hs : s ^ 2 ≤ W) (hn : n ≤ W) (hw : allowance m u ≤ W)
    (hc : Mixed p A k u) (ht : J ≤ T) :
    Controlled d k J ((Active.mixed hc).build S hs hn hw z ha).plan :=
  clusters S hf _ _ hd z ha hc (Finset.Subset.refl _) ht

end Controlled
end GI.Vector.Homogeneous.Terminal
