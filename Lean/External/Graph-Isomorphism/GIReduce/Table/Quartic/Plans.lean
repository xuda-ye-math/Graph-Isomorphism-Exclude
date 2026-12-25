module

public import GIReduce.Table.Quartic.Terminals
public import GIReduce.Table.Label.Policy

@[expose] public section

/-!
# Every point of a sparse plan uses its original layer

Grouping and stabilizing labels change the named subgroups. They
preserve the local actions at every terminal, including when the
stabilizer has index one and the redundant split is discarded.
-/

namespace GI.Tables.Fixed.Quartic.AllListed

open GI.Faithful GI.Tables.Label

variable {G H : Type} [Group G] [Group H] {s d n m W u a b c : ℕ}
    {R : Numbered d s G} {M K P Q T : Subgroup H}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {A B : Finset (Fin n)} {p : Layer ρ σ}

private theorem cast_size {a' : ℕ} {z : Built M K d W a b} {h : a = a'}
    (hz : AllListed d z.plan) :
    AllListed d (cast (congrArg (fun v => Built M K d W v b) h) z).plan := by
  cases h
  exact hz

private theorem cast_groups {z : Built P Q d W a b} {hm : P = M} {hk : Q = K}
    (hz : AllListed d z.plan) :
    AllListed d (cast (congrArg₂ (fun U V => Built U V d W a b) hm hk) z).plan := by
  cases hm
  cases hk
  exact hz

private theorem refine {e : Refinement M K P Q} {hp : e.lower.gens.length ≤ W}
    {hq : e.upper.gens.length ≤ W} {hi : e.reps.length ≤ W} {he : P = M → Q = K}
    {child : Built P Q d W a b} {hb : e.reps.length * b ≤ c}
    (h : AllListed d child.plan) :
    AllListed d (Built.refine e hp hq hi he child hb).plan := by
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
    (hl : AllListed d low.plan) (hr : AllListed d high.plan) :
    AllListed d (z.partition S hs hb low high).plan := by
  unfold Label.Input.partition
  apply cast_size (h := show (A \ B).card + B.card = A.card by
    rw [Finset.card_sdiff_of_subset hb,Nat.sub_add_cancel (Finset.card_le_card hb)])
  exact ⟨hl,hr⟩

variable (S : Scope R H) (hp : ListedLayer p d) (h : Limits p s d W)
    (hu : 2 ^ u ≤ W) (ho : ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ u)
    (z : Label.Input ρ A M K T) (ha : 1 ≤ A.card)

include hp in
theorem fixed (hm : M ≤ ρ.atPoints A) : AllListed d (z.fixed S p h ha hm).plan := by
  induction A, M, K, T, z, ha, hm using Label.Input.fixed.induct S p h with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.fixed,dite_eq_left hs]
    exact hp
  | case2 _ _ _ _ _ _ _ hs _ _ _ _ _ il ih =>
    rw [Label.Input.fixed,dite_eq_right hs]
    exact partition il ih

include hp in
theorem local_plan (hr : (A.image p.parent).card ≤ 1) :
    AllListed d (Label.Input.localListed S p h hu ho z ha hr).plan := by
  unfold Label.Input.localListed
  split
  · exact hp
  unfold Label.Input.step
  apply refine
  exact fixed S hp h _ ha _

include hp in
theorem clusters (hab : A ⊆ B) :
    AllListed d (z.clustersOn S p h
      (fun y hy _ => Label.Input.localListed S p h hu ho y hy) ha hab).plan := by
  induction A, M, K, T, z, ha, hab using Label.Input.clustersOn.induct S p h
    (B := B) (fun y hy _ => Label.Input.localListed S p h hu ho y hy) with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.clustersOn,dite_eq_left hs]
    exact local_plan S hp h hu ho _ _ _
  | case2 _ _ _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ il ih =>
    rw [Label.Input.clustersOn,dite_eq_right hs]
    dsimp only [Label.Input.step]
    apply refine
    apply partition
    · exact il
    exact ih

include hp in
theorem build (hs : s ^ 2 ≤ W) (hn : n ≤ W) (hw : allowance m u ≤ W) :
    AllListed d ((Policy.listed (p := p) ho).build hs hn hw S z ha).plan :=
  clusters S hp _ _ ho z ha (Finset.Subset.refl _)

end GI.Tables.Fixed.Quartic.AllListed
