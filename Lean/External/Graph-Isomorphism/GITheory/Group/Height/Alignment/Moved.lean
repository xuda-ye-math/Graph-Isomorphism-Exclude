module

public import GITheory.Group.Height.Alignment.Budget
public import GITheory.Group.Height.Section.Letters
public import GITheory.Group.Simple.Alternating.Stabilizer

@[expose] public section

/-!
# The orbit moved by the last residual

Every moved letter has an orbit larger than the stricter threshold.
Two such orbits must meet. The sign argument then identifies the
entire residual image, including its pointwise action off this orbit.
-/

namespace GI.Height.Alignment

open Equiv GI.RightAction Subgroup
open scoped Classical

structure Survives (t s : ℕ) : Prop extends Near t s where
  lower : 7 ≤ s
  late : ¬ Alternating.TypeI s
  price : Alternating.price s = Alternating.price t

variable {s t : ℕ}

theorem survives (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t)
    (hs : Near t s) (hp : Alternating.price t ≤ 1 + Alternating.price s) :
    Survives t s := by
  have he := hs.le
  have hl := hs.lower ht hII
  have hm := Alternating.price_mono (by omega : 2 ≤ s) he
  have hh : Alternating.price s = Alternating.price t := by
    unfold Alternating.price multiplier at hp hm ⊢
    omega
  refine ⟨hs,hl,?_,hh⟩
  intro hi
  have hn : s < t := lt_of_le_of_ne he (by intro e; rw [e] at hi; exact hII hi)
  have := Alternating.price_gap ht hII (by omega : 2 ≤ s) hn (.inl hi)
  unfold multiplier at this
  omega

variable {G X : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    {D : Subgroup G} [D.Normal] {j : ℕ}

private theorem even (ht : 5 ≤ t) (hc : Alternating.price t ≤ j+1)
    (ha : At (j+1-Alternating.price t) (G ⧸ D)) (hw : residual j G ≤ D)
    (f : D →* Perm X) (w : residual j G) : f (inclusion hw w) ∈ alternatingGroup X := by
  rw [Perm.mem_alternatingGroup]
  by_contra hn
  have h := (residual.obstruction hc ha hw (Perm.sign.comp f) w hn).trans
    (height.le_iff.mpr At.abelian)
  have := Alternating.positive ht
  unfold Alternating.price multiplier at h
  omega

variable (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) (hc : Alternating.price t ≤ j+1)
    (ha : At (j+1-Alternating.price t) (G ⧸ D)) (hw : residual j G ≤ D)
    (f : D →* Perm X) (hs : Nat.card X ≤ t)

include main estimates ht hII hc ha hs

private theorem moved (x : X) (w : residual j G) (hx : f (inclusion hw w) x ≠ x) :
    Survives t (Nat.card (Orbit.points (ofPerm f) x)) ∧
      alternatingGroup (Orbit.points (ofPerm f) x) ≤ (Orbit.project (ofPerm f) x).range := by
  have hn : Orbit.project (ofPerm f) x (inclusion hw w) ≠ 1 := by
    intro he
    have := Orbit.detects (ofPerm f) x he
    rw [toPerm_ofPerm] at this
    exact hx this
  have hp := residual.obstruction hc ha hw (Orbit.project (ofPerm f) x) w hn
  have hb := (Orbit.bound (ofPerm f) x).trans hs
  obtain ⟨hl,he,hu⟩ := large_projection main estimates ht hII _ (Orbit.transitive (ofPerm f) x) hb hp
  exact ⟨survives ht hII ⟨hb,he⟩ (hp.trans (Alternating.sign _ hl hu)),hu⟩

private theorem same_orbit (x : X) (w : residual j G) (hx : f (inclusion hw w) x ≠ x)
    (y : X) (v : residual j G) (hy : f (inclusion hw v) y ≠ y) :
    y ∈ Set.range ((ofPerm f).act x) := by
  let ρ := ofPerm f
  let u := (Set.range (ρ.act x)).toFinset
  let z := (Set.range (ρ.act y)).toFinset
  have hx' := (moved main estimates ht hII hc ha hw f hs x w hx).1.large
  have hy' := (moved main estimates ht hII hc ha hw f hs y v hy).1.large
  have hu : u.card = Nat.card (Orbit.points ρ x) := by
    rw [Nat.card_eq_fintype_card]; exact Set.toFinset_card _
  have hz : z.card = Nat.card (Orbit.points ρ y) := by
    rw [Nat.card_eq_fintype_card]; exact Set.toFinset_card _
  have hb := (Finset.card_le_univ (u ∪ z)).trans ((Nat.card_eq_fintype_card.symm).le.trans hs)
  have hi := Finset.card_union_add_card_inter u z
  change 2^20*t < 2^20*Nat.card (Orbit.points ρ x) + t at hx'
  change 2^20*t < 2^20*Nat.card (Orbit.points ρ y) + t at hy'
  obtain ⟨a,haa⟩ := Finset.card_pos.mp (show 0 < (u ∩ z).card by omega)
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp haa
  obtain ⟨g,hg⟩ := Set.mem_toFinset.mp ha
  obtain ⟨k,hk⟩ := Set.mem_toFinset.mp hb
  exact ⟨g*k⁻¹,by rw [ρ.act_mul,hg,← hk,ρ.act_inv]⟩

/-- The image on all letters is exactly the supported alternating group. -/
theorem support (q : residual j G →* alternatingGroup X)
    (hq : ∀ w, (q w).val = f (inclusion hw w)) (w : residual j G) (hn : q w ≠ 1) :
    ∃ u : Finset X, Survives t u.card ∧ q.range = GI.Alternating.onLetters u := by
  obtain ⟨x,hx⟩ : ∃ x, f (inclusion hw w) x ≠ x := by
    by_contra! hh
    exact hn (Subtype.ext ((hq w).trans (Perm.ext hh)))
  let ρ := ofPerm f
  let Y := Orbit.points ρ x
  let u := (Set.range (ρ.act x)).toFinset
  have hu : u.card = Nat.card Y := by
    rw [Nat.card_eq_fintype_card]; exact Set.toFinset_card _
  obtain ⟨hl,hr⟩ := moved main estimates ht hII hc ha hw f hs x w hx
  refine ⟨u,hu.symm ▸ hl,Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · rintro _ ⟨v,rfl⟩
    apply GI.Alternating.mem_onLetters.mpr
    intro y hy
    rw [Perm.mem_support,hq] at hy
    exact Set.mem_toFinset.mpr (same_orbit main estimates ht hII hc ha hw f hs x w hx y v hy)
  let g := Orbit.project ρ x
  let p := (g.comp (inclusion hw)).codRestrict (alternatingGroup Y) (even ht hc ha hw g)
  have hp : p w ≠ 1 := by
    intro he
    have h := Orbit.detects ρ x (show g (inclusion hw w) = 1 from congrArg Subtype.val he)
    rw [show ρ = _ from rfl,toPerm_ofPerm] at h
    exact hx h
  have hsur := Sign.survives hw g p (fun _ => rfl) ((by decide : 5 ≤ 7).trans hl.lower) hr w hp
  have hk : q.ker ≤ p.ker := by
    intro v hv
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    apply Perm.ext
    intro y
    apply Subtype.ext
    change (ofPerm f).toPerm (inclusion hw v) y.val = y.val
    rw [toPerm_ofPerm,← hq,MonoidHom.mem_ker.mp hv]
    rfl
  obtain ⟨b,hb,_⟩ := Simple.descend_range q p hsur hk
  let e := (GI.Alternating.onLettersEquiv u hu).trans (Finite.equivFin Y).altCongrHom.symm
  rw [Nat.card_congr e.toEquiv]
  exact Nat.card_le_card_of_surjective _ hb

omit hc ha hs in
/-- A permutation subgroup without a large supported alternating group
falls below the parent price. The action may have several orbits. -/
theorem proper_alt (U : Subgroup (Perm X)) (hb : Nat.card X ≤ t)
    (hn : ∀ u : Finset X, 2^20*t < 2^20*u.card + t →
      ¬ (GI.Alternating.onLetters u).map (alternatingGroup X).subtype ≤ U) :
    height U < Alternating.price t := by
  let j := Alternating.price t - 1
  have hc : Alternating.price t = j+1 := by
    have := Alternating.positive ht
    unfold j Alternating.price multiplier
    omega
  have ha : At (j+1-Alternating.price t) (U ⧸ residual 0 U) := by
    rw [hc,Nat.sub_self]
    exact residual.quotient _ _
  have hw := residual.antitone U (Nat.zero_le j)
  let f := U.subtype.comp (residual 0 U).subtype
  let q := (f.comp (inclusion hw)).codRestrict (alternatingGroup X) (even ht hc.le ha hw f)
  suffices At j U by have := height.le_iff.mpr this; omega
  apply residual.bot.mp
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  by_contra hne
  let w : residual j U := ⟨x,hx⟩
  have hq : q w ≠ 1 := fun he => hne (Subtype.ext (congrArg (fun y : alternatingGroup X => y.val) he))
  obtain ⟨u,hs,he⟩ := support main estimates ht hII hc.le ha hw f hb q (fun _ => rfl) w hq
  apply hn u hs.large
  rw [← he]
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  exact v.val.property

end GI.Height.Alignment
