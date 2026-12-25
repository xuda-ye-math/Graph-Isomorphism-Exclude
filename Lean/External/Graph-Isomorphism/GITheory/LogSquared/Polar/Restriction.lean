module

public import GITheory.LogSquared.Polar.Derived

@[expose] public section

/-!
# Passing a chart to a subgroup containing the derived group
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)
variable {G : Type} [Group G]
variable {Z : Type} [AddCommGroup Z] [Module F Z]

namespace Chart
variable (C : Chart F G Z l) (D : Block F l k)
open scoped commutatorElement

structure Inside (K : Subgroup G) : Prop where
  levi : ∀ g, C.levi g ∈ K
  upper : ∀ X, C.up.act X ∈ K
  lower : ∀ X, C.down.act X ∈ K

variable {C} {K J : Subgroup G} (h : C.Inside K)

include h in
theorem Inside.enlarge (hle : K ≤ J) : C.Inside J :=
  ⟨fun g => hle (h.levi g),fun X => hle (h.upper X),fun X => hle (h.lower X)⟩

include h in
theorem Inside.derived [Finite F] (hl : 4 ≤ l) : C.Inside ⁅K,K⁆ := by
  have : Nontrivial (Fin l) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hp : Group.IsPerfect SL(l,F) :=
    GI.LinearRoot.perfect (Or.inl (by rw [Nat.card_fin]; omega))
  have hr : C.levi.range ≤ K := by
    rintro _ ⟨g,rfl⟩
    exact h.levi g
  refine ⟨?_,shear_derived C.up_covariant K h.upper h.levi hl,
    shear_derived C.down_covariant K h.lower (fun g => h.levi _) hl⟩
  intro g
  apply Subgroup.commutator_mono hr hr
  rw [← Subgroup.map_top,← Subgroup.map_commutator]
  change C.levi g ∈ (commutator SL(l,F)).map C.levi
  rw [hp.commutator_eq_top,Subgroup.map_top]
  exact ⟨g,rfl⟩

variable {T : Type} [Group T] (f : T →* G) (hf : Function.Injective f)

include hf in
theorem lift (hh : C.Inside f.range) :
    ∃ A : Chart F T Z l, A.rep = C.rep.comp f := by
  choose d hd using fun g => show ∃ y, f y = C.levi g from hh.levi g
  choose u hu using fun X => show ∃ y, f y = C.up.act X from hh.upper X
  choose v hv using fun X => show ∃ y, f y = C.down.act X from hh.lower X
  let L : SL(l,F) →* T := MonoidHom.mk' d (by
    intro g h
    apply hf
    rw [map_mul,hd,hd,hd,map_mul])
  let U : Shears F T l := ⟨u,by intro x y; apply hf; rw [map_mul,hu,hu,hu,C.up.add]⟩
  let V : Shears F T l := ⟨v,by intro x y; apply hf; rw [map_mul,hv,hv,hv,C.down.add]⟩
  refine ⟨⟨C.twist,C.twice,C.sign,C.rep.comp f,C.faithful.comp hf,L,U,V,?_,?_,?_⟩,rfl⟩
  · intro g x y z
    change C.rep (f (d g)) _ = _
    rw [hd,C.diagonal]
  · intro X x y z
    change C.rep (f (u X)) _ = _
    rw [hu,C.upper]
  intro X x y z
  change C.rep (f (v X)) _ = _
  rw [hv,C.lower]

end Chart
end GI.LogSquared.Polar
