module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Basis
public import GIMachine.First.Quartic.LabelScheme.Native

@[expose] public section

/-!
# Terminal cells still use the shared point layer

Subgroup casts and passing to a child change neither point labels
nor parent numbering. This holds also after point bisection.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

namespace Original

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
    (hu : 2 ^ u ≤ W)
    (z : Label.Input ρ A M K T) (ha : 1 ≤ A.card)

private theorem point (hs : A.card = 1) (hb : 1 ≤ b) :
    Native p (z.point p h hs hb).plan := by
  let x := Subset.Domain.single A hs
  have hx := z.domain.singleton x (Subset.Domain.single_eq _ hs)
  exact ⟨x,hx.1,hx.2,rfl⟩

theorem points (hw : 2 ^ A.card ≤ W) : Native p (z.points S p h ha hw).plan := by
  induction A, M, K, T, z, ha, hw using Label.Input.points.induct S p h with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.points,dite_eq_left hs]
    exact point _ _ _ _
  | case2 _ _ _ _ _ _ _ hs _ _ _ _ _ _ _ _ il ih =>
    rw [Label.Input.points,dite_eq_right hs]
    dsimp only [Label.Input.step]
    apply refine
    apply partition
    · exact il
    exact ih

variable (mode : Active p B d u)

theorem local_plan (hab : A ⊆ B) (hr : (A.image p.parent).card ≤ 1) :
    Native p (Rule.atCluster mode S h hu z ha hab hr).plan := by
  cases mode with
  | standard t =>
    cases t with
    | listed ho => exact LabelScheme.Native.local_plan S h hu ho z ha hr
    | natural hp =>
      dsimp only [Rule.atCluster,Label.Input.localPoints]
      exact points _ _ _ _ _
  | letters _ ht =>
    dsimp only [Rule.atCluster,Active.localLetters]
    exact points _ _ _ _ _
  | mixed hm =>
    dsimp only [Rule.atCluster,Mixed.localPlan]
    split
    · exact points _ _ _ _ _
    dsimp only [Label.Input.step]
    apply refine
    exact LabelScheme.Native.fixed S h _ ha _

theorem clusters (hab : A ⊆ B) :
    Native p (z.clustersOn S p h (Rule.atCluster mode S h hu) ha hab).plan := by
  induction A, M, K, T, z, ha, hab using Label.Input.clustersOn.induct S p h
    (B := B) (Rule.atCluster mode S h hu) with
  | case1 _ _ _ _ _ _ _ hs =>
    rw [Label.Input.clustersOn,dite_eq_left hs]
    exact local_plan S h hu _ _ mode _ _
  | case2 _ _ _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ il ih =>
    rw [Label.Input.clustersOn,dite_eq_right hs]
    dsimp only [Label.Input.step]
    apply refine
    apply partition
    · exact il
    exact ih

end Original

open Initial in
theorem native (v : Problem) : Native v.P (v.z.build v.S v.x.r v.x.t).plan := by
  have eq := Rule.build_eq v.z.mode
    ((source v).degree v.S v.x.r v.x.t (side v) (side v) v.m v.u)
    ((source v).points_count v.S v.x.r v.x.t (side v) (side v) v.m v.u)
    ((source v).expansion v.S v.x.r v.x.t (side v) (side v) v.m v.u)
    v.S (source v) v.z.positive
  erw [← eq]
  exact Original.clusters v.S (basis v).h (basis v).hu (source v)
    v.z.positive v.z.mode (Finset.Subset.refl _)

end GI.Quartic.TableRAM.Primitive.Labelled.Plan

