module

public import GIReduce.Table.Quartic.Plans

@[expose] public section

/-!
# Preservation of the invisible subgroup in listed label plans

Every terminal action kills the invisible subgroup. At a refinement
this subgroup belongs to the new lower group, so even the individual
fragment transporters contain complete fibers. The proof follows the
input construction, including its discarded index-one refinements.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m W u a b c : ℕ}
    {R : Numbered d s G} {M K P Q T J : Subgroup H}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {A B : Finset (Fin n)} {p : Layer ρ σ}

def Preserved (J : Subgroup H) : {M K : Subgroup H} → Scheme H M K → Prop
  | _, _, .point q => J ≤ q.action.toPerm.ker
  | _, _, .group _ _ lo hi => Preserved J lo ∧ Preserved J hi
  | _, _, .refine (P := P) _ child => J ≤ P ∧ Preserved J child

namespace Preserved

private theorem cast_size {a' : ℕ} {z : Built M K d W a b} {h : a = a'}
    (hz : Preserved J z.plan) :
    Preserved J (cast (congrArg (fun v => Built M K d W v b) h) z).plan := by
  cases h
  exact hz

private theorem cast_groups {z : Built P Q d W a b} {hm : P = M} {hk : Q = K}
    (hz : Preserved J z.plan) :
    Preserved J (cast (congrArg₂ (fun U V => Built U V d W a b) hm hk) z).plan := by
  cases hm
  cases hk
  exact hz

private theorem refine {e : Refinement M K P Q} {hp : e.lower.gens.length ≤ W}
    {hq : e.upper.gens.length ≤ W} {hi : e.reps.length ≤ W} {he : P = M → Q = K}
    {child : Built P Q d W a b} {hb : e.reps.length * b ≤ c}
    (hj : J ≤ P) (h : Preserved J child.plan) :
    Preserved J (Built.refine e hp hq hi he child hb).plan := by
  unfold Built.refine
  split
  · exact ⟨hj,h⟩
  rename_i ht
  have hm := e.valid.eq_of_one ht
  exact cast_groups (hm := hm) (hk := he hm) h

private theorem partition {S : Scope R H} {z : Label.Input ρ A M K T}
    {hs : s ^ 2 ≤ W} {hb : B ⊆ A}
    {low : Built M (middle ρ B M T) d W (A \ B).card b}
    {high : Built (middle ρ B M T) K d W B.card b}
    (hl : Preserved J low.plan) (hr : Preserved J high.plan) :
    Preserved J (z.partition S hs hb low high).plan := by
  unfold Label.Input.partition
  apply cast_size (h := show (A \ B).card + B.card = A.card by
    rw [Finset.card_sdiff_of_subset hb,Nat.sub_add_cancel (Finset.card_le_card hb)])
  exact ⟨hl,hr⟩

variable (S : Scope R H) (hf : J ≤ ρ.toPerm.ker) (h : Limits p s d W)
    (hu : 2 ^ u ≤ W) (ho : ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ u)
    (z : Label.Input ρ A M K T) (ha : 1 ≤ A.card)

include hf

private theorem points (C : Finset (Fin n)) : J ≤ ρ.atPoints C := by
  intro g hg
  exact (ρ.mem_atPoints _ _).mpr fun x _ => (ρ.ker_iff_fixed _).mp (hf hg) x

theorem fixed (hm : M ≤ ρ.atPoints A) : Preserved J (z.fixed S p h ha hm).plan := by
  induction A, M, K, T, z, ha, hm using Label.Input.fixed.induct S p h with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.fixed,dite_eq_left hs]
    exact hf
  | case2 _ _ _ _ _ _ _ hs _ _ _ _ _ il ih =>
    rw [Label.Input.fixed,dite_eq_right hs]
    exact partition il ih

theorem local_plan (hr : (A.image p.parent).card ≤ 1) (ht : J ≤ T) :
    Preserved J (Label.Input.localListed S p h hu ho z ha hr).plan := by
  unfold Label.Input.localListed
  split
  · exact hf
  unfold Label.Input.step
  apply refine
  · rw [tuple_fixed]
    exact le_inf ((le_inf ht (points hf A)).trans z.domain.lower) (points hf A)
  exact fixed S hf h _ ha _

theorem clusters (hab : A ⊆ B) (ht : J ≤ T) :
    Preserved J (z.clustersOn S p h
      (fun y hy _ => Label.Input.localListed S p h hu ho y hy) ha hab).plan := by
  induction A, M, K, T, z, ha, hab using Label.Input.clustersOn.induct S p h
    (B := B) (fun y hy _ => Label.Input.localListed S p h hu ho y hy) with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.clustersOn,dite_eq_left hs]
    exact local_plan S hf h hu ho _ _ _ ht
  | case2 A _ _ _ z _ _ hs _ _ j _ _ _ _ _ _ _ _ il ih =>
    rw [Label.Input.clustersOn,dite_eq_right hs]
    dsimp only [Label.Input.step]
    apply refine
    · have hc := le_inf ht (points hf A)
      exact le_inf (hc.trans z.domain.lower) (hc.trans (stabilizes_image p j.sub))
    apply partition
    · exact il (le_inf ht (points hf _))
    exact ih ht

theorem build (hs : s ^ 2 ≤ W) (hn : n ≤ W) (hw : allowance m u ≤ W) (ht : J ≤ T) :
    Preserved J ((Policy.listed (p := p) ho).build hs hn hw S z ha).plan :=
  clusters S hf _ _ ho z ha (Finset.Subset.refl _) ht

end Preserved
end GI.Vector.Homogeneous.Terminal
