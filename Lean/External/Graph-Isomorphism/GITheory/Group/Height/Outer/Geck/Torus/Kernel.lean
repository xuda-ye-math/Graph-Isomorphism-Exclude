module

public import GITheory.Group.Height.Outer.Geck.Torus.Semilinear
public import Mathlib.GroupTheory.Solvable

@[expose] public section

/-!
# The kernel fixing every root group is metabelian

The normalized field part on each root is a homomorphism. Finite
field automorphisms commute, so the derived subgroup acts by scalar
multiplication on all roots. These actions commute, and the roots
generate the ambient group.
-/

noncomputable section

namespace GI.Geck.Bruhat.RootWeights

open GI.Height.OuterBudget

variable {G I B : Type*} [Group G] [Group B] {H : Subgroup G} {X : I → Subgroup G}
    {F : I → Type*} [∀ i, Field (F i)] [∀ i, Finite (F i)] (w : RootWeights H X F)
    (ρ : B →* MulAut G) (hx : ∀ b i, (X i).map (ρ b).toMonoidHom = X i)
    (ht : ∀ b, H.map (ρ b).toMonoidHom = H) (hs : w.Squares)

def fieldMap (i : I) : B →* RingAut (F i) :=
  MonoidHom.mk' (fun b => (w.action i (ρ b) (hx b i) (ht b) hs).field) (by
    intro a b
    let r := w.action i (ρ a) (hx a i) (ht a) hs
    let s := w.action i (ρ b) (hx b i) (ht b) hs
    let t := w.action i (ρ (a*b)) (hx (a*b) i) (ht (a*b)) hs
    have he : ∀ u, (ρ a * ρ b) (w.x i u) = w.x i (t.field u * t.coeff) := by
      intro u
      rw [← map_mul]
      exact t.apply u
    exact Action.field_unique (w := w) (i := i) (a := ρ a * ρ b)
      ⟨t.field,t.coeff,t.ne,he⟩ (r.mul s))

include hx ht hs in
theorem derived_scalar (i : I) {b : B} (hb : b ∈ Subgroup.derivedSeries B 1) :
    ∃ c : F i, c ≠ 0 ∧ ∀ u, ρ b (w.x i u) = w.x i (u*c) := by
  have hd : Subgroup.derivedSeries B 1 ≤ (w.fieldMap ρ hx ht hs i).ker := by
    rw [Subgroup.derivedSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,
      RankTwo.field_commute]
  let r := w.action i (ρ b) (hx b i) (ht b) hs
  have hr : r.field = 1 := MonoidHom.mem_ker.mp (hd hb)
  refine ⟨r.coeff,r.ne,fun u => ?_⟩
  rw [r.apply,hr]
  rfl

include hx ht hs in
theorem derived_commute (gen : (⨆ i, X i) = ⊤)
    {a b : B} (ha : a ∈ Subgroup.derivedSeries B 1) (hb : b ∈ Subgroup.derivedSeries B 1) :
    ρ (a*b) = ρ (b*a) := by
  let L := (ρ (a*b)).toMonoidHom.eqLocus (ρ (b*a)).toMonoidHom
  have hl : (⨆ i, X i) ≤ L := by
    refine iSup_le fun i g hg => ?_
    obtain ⟨u,rfl⟩ := (w.mem i g).mp hg
    obtain ⟨x,_,hax⟩ := w.derived_scalar ρ hx ht hs i ha
    obtain ⟨y,_,hby⟩ := w.derived_scalar ρ hx ht hs i hb
    change ρ (a*b) (w.x i u) = ρ (b*a) (w.x i u)
    rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,hby,hax,hax,hby,
      mul_assoc,mul_comm y,mul_assoc]
  rw [gen] at hl
  exact MulEquiv.ext fun g => hl (Subgroup.mem_top g)

include hx ht hs in
theorem metabelian (hi : Function.Injective ρ) (gen : (⨆ i, X i) = ⊤) :
    Subgroup.derivedSeries B 2 = ⊥ := by
  rw [Subgroup.derivedSeries_succ,Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro a ha
  exact Subgroup.mem_centralizer_iff.mpr fun _ hb =>
    hi (w.derived_commute ρ hx ht hs gen hb ha)

end GI.Geck.Bruhat.RootWeights

end
