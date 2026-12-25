module

public import GIReduce.Bound.LogSquared.OneSided.Plan

@[expose] public section

/-!
# The invisible subgroup and the true cluster width survive bisection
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
variable {W a b g : ℕ} {M K P Q T J : Subgroup H}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {A B : Finset (Fin n)} {p : Layer ρ σ}

namespace Ready

private theorem cast_size {a' : ℕ} {z : Built M K k W a b} {h : a = a'}
    (hz : Ready d J z.plan) :
    Ready d J (cast (congrArg (fun v => Built M K k W v b) h) z).plan := by
  cases h
  exact hz

private theorem cast_groups {z : Built P Q k W a b} {hm : P = M} {hk : Q = K}
    (hz : Ready d J z.plan) :
    Ready d J (cast (congrArg₂ (fun U V => Built U V k W a b) hm hk) z).plan := by
  cases hm
  cases hk
  exact hz

private theorem refine {e : Refinement M K P Q} {hp : e.lower.gens.length ≤ W}
    {hq : e.upper.gens.length ≤ W} {hi : e.reps.length ≤ W} {he : P = M → Q = K}
    {child : Built P Q k W a b} {hb : e.reps.length * b ≤ g}
    (hj : J ≤ P) (h : Ready d J child.plan) :
    Ready d J (Built.refine e hp hq hi he child hb).plan := by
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
    (hl : Ready d J low.plan) (hr : Ready d J high.plan) :
    Ready d J (z.partition S hs hb low high).plan := by
  unfold Label.Input.partition
  apply cast_size (h := show (A \ B).card + B.card = A.card by
    rw [Finset.card_sdiff_of_subset hb,Nat.sub_add_cancel (Finset.card_le_card hb)])
  exact ⟨hl,hr⟩

variable (S : Scope R H) (hf : J ≤ ρ.toPerm.ker) (h : Limits p s k W)
    (short : ∀ j, (p.children j).points.length ≤ d)
    (z : Label.Input ρ A M K T) (ha : 1 ≤ A.card)

include hf

private theorem points (C : Finset (Fin n)) : J ≤ ρ.atPoints C := by
  intro g hg
  exact (ρ.mem_atPoints _ _).mpr fun x _ => (ρ.ker_iff_fixed _).mp (hf hg) x

include short in
theorem bisect (hw : 2 ^ A.card ≤ W) (ht : J ≤ T) :
    Ready d J (z.points S p h ha hw).plan := by
  induction A, M, K, T, z, ha, hw using Label.Input.points.induct S p h with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.points,dite_eq_left hs]
    exact ⟨short,hf⟩
  | case2 A _ _ _ z _ _ hs _ j =>
    rename_i il ih
    rw [Label.Input.points,dite_eq_right hs]
    dsimp only [Label.Input.step]
    apply refine
    · have hc := le_inf ht (points hf A)
      exact le_inf (hc.trans z.domain.lower)
        (preserves_of_fixed (hc.trans (inf_le_right.trans (ρ.atPoints_anti j.sub))))
    apply partition
    · exact il (le_inf ht (points hf _))
    exact ih ht

include short in
theorem clusters (hu : 2 ^ u ≤ W) (thin : Thin p B u) (hab : A ⊆ B) (ht : J ≤ T) :
    Ready d J (z.clustersOn S p h (Active.localLetters S p h hu thin) ha hab).plan := by
  induction A, M, K, T, z, ha, hab using Label.Input.clustersOn.induct S p h
    (B := B) (Active.localLetters S p h hu thin) with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.clustersOn,dite_eq_left hs]
    exact bisect S hf h short _ _ _ ht
  | case2 A _ _ _ z _ _ hs _ _ j =>
    rename_i il ih
    rw [Label.Input.clustersOn,dite_eq_right hs]
    dsimp only [Label.Input.step]
    apply refine
    · have hc := le_inf ht (points hf A)
      exact le_inf (hc.trans z.domain.lower) (hc.trans (stabilizes_image p j.sub))
    apply partition
    · exact il (le_inf ht (points hf _))
    exact ih ht

include short in
theorem letters (hk : ∀ i, (p.children i).points.length ≤ k)
    (thin : Thin p A u) (hs : s^2 ≤ W) (hn : n ≤ W) (hw : allowance m u ≤ W) (ht : J ≤ T) :
    Ready d J ((Active.letters hk thin).build S hs hn hw z ha).plan :=
  clusters S hf _ short z ha _ thin (Finset.Subset.refl _) ht

end Ready

end GI.LogSquared.Wide.OneSided
end
