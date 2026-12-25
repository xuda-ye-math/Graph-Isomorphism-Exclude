module

public import GIReduce.Bound.Ordinary.Elementary.Probe
public import GIReduce.Bound.Ordinary.Elementary.Image
public import GIReduce.Vector.Affine.Principal

@[expose] public section

/-!
# Remaining large affine equations

An origin test returns the two vectors for linear transport. A failed
origin test runs the visible-section search, which either recovers the
answer by translations or exhibits a perfect chief section. In both
residual cases the entire linear kernel is silent.
-/

namespace GI.Vector.Affine.Job

variable {p d c : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N}

namespace WideOrbit

variable (h : x.WideOrbit c)
include h

theorem large_image {H : Type} [Group H] (f : N.G →* H)
    (hs : Silent N.action x.f f.ker) : c < Nat.card f.range := by
  have hs' : Silent N.action x.f f.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact hs
  obtain ⟨_,g,hg,_⟩ := x.descends f.rangeRestrict hs' f.rangeRestrict_surjective
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have e : Set.range g = Set.range x.f := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨z,rfl⟩ := f.rangeRestrict_surjective u
      exact ⟨z,(hg z).2.symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨f.rangeRestrict z,(hg z).2⟩
  exact h.source.trans_le (e ▸
    Nat.card_le_card_of_surjective (Set.rangeFactorization g) Set.rangeFactorization_surjective)

theorem moving (hc : 0 < c) (v : N.V) (hv : x.origin = some v) :
    v ≠ 0 ∧ x.target+v ≠ 0 := by
  have nonconstant (f : N.G → N.V) (hf : c < Nat.card (Set.range f)) (a : N.V)
      (ha : ∀ g, f g = a) : False := by
    have he : Set.range f = {a} := by
      ext y
      exact ⟨fun ⟨u,hu⟩ => hu.symm.trans (ha u),fun h => ⟨1,(ha _).trans h.symm⟩⟩
    rw [he,Nat.card_unique] at hf
    omega
  constructor
  · intro he
    apply nonconstant _ h.source 0
    intro g
    rw [← x.origin_some hv,he,map_zero,sub_self]
  · intro he
    apply nonconstant _ h.target x.target
    intro g
    change N.action.act g x.target + x.f g = x.target
    rw [← x.origin_some hv,← add_sub_assoc,← map_add,he,map_zero]
    exact (zero_sub _).trans (eq_neg_of_add_eq_zero_left he).symm

end WideOrbit

inductive Shape (x : Job N) where
  | linear (v : N.V) (origin : x.origin = some v)
  | perfect (w : x.Seed) (nonprincipal : ¬ Principal N.action x.f)

theorem Shape.silent (z : x.Shape) (hs : N.action.Simple) :
    Silent N.action x.f N.action.left.ker := by
  cases z with
  | linear v hv =>
    have hk : Kills N.action N.action.left.ker :=
      fun g hg => (N.action.left_eq_one g).mp hg
    exact ⟨hk,fun g hg => by rw [← x.origin_some hv,hk _ hg,sub_self]⟩
  | perfect w _ => exact w.linear_silent hs

theorem Shape.silent_of_kills (z : x.Shape) (hs : N.action.Simple) {J : Subgroup N.G}
    (hj : Kills N.action J) : Silent N.action x.f J :=
  ⟨hj,fun g hg => (z.silent hs).2 g ((N.action.left_eq_one _).mpr (hj g hg))⟩

end GI.Vector.Affine.Job
