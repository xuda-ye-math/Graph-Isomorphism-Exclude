module

public import GITheory.Abelian.Types.Projection

@[expose] public section

/-!
# Primitive central idempotents of the commutant

A label range has no proper nonzero subspace that is both subgroup stable
and closed under the commutant. Thus a single simple submodule generates
its entire label range under equivariant endomorphisms.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

abbrev Index (ρ : LinearRight F G V) (H : Subgroup G) := Label (ρ.intertwiners H)

theorem part_stable (a : Index ρ H) : StableOn ρ H (part a) := by
  rintro g hg _ ⟨v,rfl⟩
  exact ⟨_,respects_of_mem (U := ⊤) a.val.property _ hg v Submodule.mem_top⟩

theorem part_fully (a : Index ρ H) : Fully ρ H (part a) := by
  rintro A _ ⟨x,rfl⟩
  exact ⟨A.val x,congrArg (fun f : ρ.intertwiners H => f.val x) (a.property.2.1 A)⟩

theorem part_minimal [Finite V] (hs : Semisimple ρ H) (a : Index ρ H)
    (hu : StableOn ρ H U) (hf : Fully ρ H U) (hle : U ≤ part a) (hn : U ≠ ⊥) :
    U = part a := by
  obtain ⟨P,hi,hc,hP,hfix⟩ := hf.central hs hu
  have hnz : P ≠ 0 := by
    intro hz
    exact hn ((Submodule.eq_bot_iff _).mpr (fun x hx =>
      (hfix x hx).symm.trans (congrArg (fun f : ρ.intertwiners H => f.val x) hz)))
  have he : P * a.val = P := (hc _).trans (Subtype.ext (LinearMap.ext fun x =>
    part_fixed _ (hle (hP x))))
  have hp := (a.property.2.2.2 P hi hc he).resolve_left hnz
  apply le_antisymm hle
  rintro _ ⟨x,rfl⟩
  rw [← hp]
  exact hP x

/-- The sum of all images of a fixed submodule under the commutant. -/
def hull (ρ : LinearRight F G V) (H : Subgroup G) (U : Submodule F V) :=
  ⨆ A : ρ.intertwiners H, U.map A.val

theorem le_hull (ρ : LinearRight F G V) (H : Subgroup G) (U : Submodule F V) :
    U ≤ hull ρ H U := by
  intro x hx
  exact (le_iSup (fun A : ρ.intertwiners H => U.map A.val) 1) ⟨x,hx,rfl⟩

theorem hull_stable (hu : StableOn ρ H U) : StableOn ρ H (hull ρ H U) := by
  intro g hg x hx
  have he : (hull ρ H U).map (ρ.act g) ≤ hull ρ H U := by
    unfold hull
    rw [Submodule.map_iSup]
    refine iSup_le fun A => le_trans ?_ (le_iSup _ A)
    rintro _ ⟨v,hv,rfl⟩
    exact (respects_of_mem A.property).map hu _ hg _ hv
  exact he ⟨x,hx,rfl⟩

theorem hull_fully (ρ : LinearRight F G V) (H : Subgroup G) (U : Submodule F V) :
    Fully ρ H (hull ρ H U) := by
  intro A x hx
  have he : (hull ρ H U).map A.val ≤ hull ρ H U := by
    unfold hull
    rw [Submodule.map_iSup]
    refine iSup_le fun B => le_trans ?_ (le_iSup _ (A*B))
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩
  exact he ⟨x,hx,rfl⟩

theorem hull_eq [Finite V] (hs : Semisimple ρ H) (a : Index ρ H)
    (hu : Constituent ρ H U) (hle : U ≤ part a) : hull ρ H U = part a := by
  refine part_minimal hs a (hull_stable hu.stable) (hull_fully _ _ _) ?_
    (fun he => hu.nonzero (bot_unique ((le_hull ρ H U).trans he.le)))
  apply iSup_le
  rintro A _ ⟨v,hv,rfl⟩
  exact part_fully a A _ (hle hv)

theorem part_constituent [Finite V] (a : Index ρ H) :
    ∃ U, Constituent ρ H U ∧ U ≤ part a :=
  (part_stable a).contains (part_nonzero a)

/-- Any two simple submodules of one component are carried into one another
by an endomorphism commuting with the whole subgroup. -/
theorem isotypic [Finite V] (hs : Semisimple ρ H) (a : Index ρ H)
    (hu : Constituent ρ H U) (hU : U ≤ part a)
    (hw : Constituent ρ H W) (hW : W ≤ part a) :
    ∃ A : ρ.intertwiners H, U.map A.val = W := by
  obtain ⟨P,hP,hfix⟩ := project hs hw.stable
  by_contra hn
  have hk : hull ρ H U ≤ P.val.ker := by
    apply iSup_le
    intro A
    have hm : U.map (P*A).val ≤ W := by
      rintro _ ⟨v,_,rfl⟩
      exact hP _
    have hz := (hw.minimal _ ((respects_of_mem (P*A).property).map hu.stable) hm).resolve_right
      (fun he => hn ⟨P*A,he⟩)
    rintro _ ⟨x,hx,rfl⟩
    exact hz.le (show (P*A).val x ∈ U.map (P*A).val from ⟨x,hx,rfl⟩)
  rw [hull_eq hs a hu hU] at hk
  exact hw.nonzero ((Submodule.eq_bot_iff _).mpr fun w hw' =>
    (hfix w hw').symm.trans (LinearMap.mem_ker.mp (hk (hW hw'))))

theorem same_label [Finite V] (hs : Semisimple ρ H) {a b : Index ρ H}
    (hu : Constituent ρ H U) (hU : U ≤ part a) (hW : W ≤ part b)
    {f : End F V} (hf : Respects ρ ρ H U f) (hm : U.map f ≤ W)
    (hn : U.map f ≠ ⊥) : a = b := by
  obtain ⟨A,hA⟩ := hf.extend hs hu.stable
  by_contra hne
  refine hn ((Submodule.eq_bot_iff _).mpr ?_)
  rintro _ ⟨x,hx,rfl⟩
  have ha : f x ∈ part a := (hA x hx) ▸ part_fully a A _ (hU hx)
  exact (part_fixed a ha).symm.trans (part_killed hne (hW (hm ⟨x,hx,rfl⟩)))

end GI.Abelian.Types
