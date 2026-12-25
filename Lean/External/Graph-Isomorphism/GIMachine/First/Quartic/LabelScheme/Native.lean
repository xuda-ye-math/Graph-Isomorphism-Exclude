module

public import GIMachine.First.Quartic.LabelScheme.Source

@[expose] public section

/-!
# All terminal references use the original layer

The proof follows the two bisection recursions, including the transport
of a child across equal subgroups when its refinement has index one.
-/

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)

namespace Native

variable {G H : Type} [Group G] [Group H] {s d n m W u a b c : ℕ}
    {R : Numbered d s G} {M K P Q T : Subgroup H}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {A B : Finset (Fin n)} {p : Layer ρ σ}

private theorem cast_size {a' : ℕ} {z : Built M K d W a b} {h : a = a'}
    (hz : Native p z.plan) :
    Native p (cast (congrArg (fun v => Built M K d W v b) h) z).plan := by
  cases h
  exact hz

private theorem cast_groups {z : Built P Q d W a b} {hm : P = M} {hk : Q = K}
    (hz : Native p z.plan) :
    Native p (cast (congrArg₂ (fun U V => Built U V d W a b) hm hk) z).plan := by
  cases hm
  cases hk
  exact hz

private theorem refine {e : Refinement M K P Q} {hp : e.lower.gens.length ≤ W}
    {hq : e.upper.gens.length ≤ W} {hi : e.reps.length ≤ W} {he : P = M → Q = K}
    {child : Built P Q d W a b} {hb : e.reps.length * b ≤ c}
    (h : Native p child.plan) :
    Native p (Built.refine e hp hq hi he child hb).plan := by
  unfold Built.refine
  split
  · exact h
  rename_i ht
  have hm := e.valid.eq_of_one ht
  exact cast_groups (hm := hm) (hk := he hm) h

private theorem partition {S : Scope R H} {z : Label.Input ρ A M K T}
    {hs : s ^ 2 ≤ W} {hb : B ⊆ A}
    {low : Built M (middle ρ B M T) d W (A \ B).card b}
    {high : Built (middle ρ B M T) K d W B.card b}
    (hl : Native p low.plan) (hr : Native p high.plan) :
    Native p (z.partition S hs hb low high).plan := by
  unfold Label.Input.partition
  apply cast_size (h := show (A \ B).card + B.card = A.card by
    rw [Finset.card_sdiff_of_subset hb,Nat.sub_add_cancel (Finset.card_le_card hb)])
  exact ⟨hl,hr⟩

variable (S : Scope R H) (h : Limits p s d W)
    (hu : 2 ^ u ≤ W) (ho : ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ u)
    (z : Label.Input ρ A M K T) (ha : 1 ≤ A.card)

private theorem point (hs : A.card = 1) (hb : 1 ≤ b) :
    Native p (z.point p h hs hb).plan := by
  let x := Subset.Domain.single A hs
  have hx := z.domain.singleton x (Subset.Domain.single_eq _ hs)
  exact ⟨x,hx.1,hx.2,rfl⟩

theorem fixed (hm : M ≤ ρ.atPoints A) : Native p (z.fixed S p h ha hm).plan := by
  induction A, M, K, T, z, ha, hm using Label.Input.fixed.induct S p h with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.fixed,dite_eq_left hs]
    exact point _ _ _ _
  | case2 _ _ _ _ _ _ _ hs _ _ _ _ _ il ih =>
    rw [Label.Input.fixed,dite_eq_right hs]
    exact partition il ih

theorem local_plan (hr : (A.image p.parent).card ≤ 1) :
    Native p (Label.Input.localListed S p h hu ho z ha hr).plan := by
  unfold Label.Input.localListed
  split
  · exact point _ _ _ _
  unfold Label.Input.step
  apply refine
  exact fixed S h _ ha _

theorem clusters (hab : A ⊆ B) :
    Native p (z.clustersOn S p h
      (fun y hy _ => Label.Input.localListed S p h hu ho y hy) ha hab).plan := by
  induction A, M, K, T, z, ha, hab using Label.Input.clustersOn.induct S p h
    (B := B) (fun y hy _ => Label.Input.localListed S p h hu ho y hy) with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.clustersOn,dite_eq_left hs]
    exact local_plan S h hu ho _ _ _
  | case2 _ _ _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ il ih =>
    rw [Label.Input.clustersOn,dite_eq_right hs]
    dsimp only [Label.Input.step]
    apply refine
    apply partition
    · exact il
    exact ih

end Native

theorem native (v : Source) : Native v.P v.plan :=
  Native.clusters v.S v.basis.h v.basis.hu v.ho v.z v.ha (Finset.Subset.refl _)

end GI.RAM.First.Quartic.LabelScheme
