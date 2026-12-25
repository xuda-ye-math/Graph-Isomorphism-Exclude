module

public import GITheory.Abelian.Types.Maps

@[expose] public section

/-!
# Projections commuting with a subgroup

The semisimple restriction gives an equivariant projection onto any stable
subspace. In particular every partial endomorphism of a submodule extends
to an element of the commutant. A submodule closed under the commutant then
has a projection in the center of that same commutant.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

theorem respects_of_mem {f : End F V} (hf : f ∈ ρ.intertwiners H) :
    Respects ρ ρ H U f :=
  fun g hg x _ => LinearMap.congr_fun ((ρ.intertwines_iff H f).mp hf g hg).symm x

theorem project [Finite V] (hs : Semisimple ρ H) (hu : StableOn ρ H U) :
    ∃ P : ρ.intertwiners H, (∀ x, P.val x ∈ U) ∧ (∀ x ∈ U, P.val x = x) := by
  obtain ⟨T,ht,h₁,h₂⟩ := hs.complement hu
  have hc : IsCompl U T := ⟨disjoint_iff.mpr h₁,codisjoint_iff.mpr h₂⟩
  let P := U.projection T hc
  have hp : P ∈ ρ.intertwiners H := by
    apply (ρ.intertwines_iff H P).mpr
    intro g hg
    apply LinearMap.ext
    intro v
    obtain ⟨u,hx,w,hw,rfl⟩ := Submodule.mem_sup.mp (h₂.ge (show v ∈ ⊤ from trivial))
    change ρ.act g (U.projection T hc (u+w)) = U.projection T hc (ρ.act g (u+w))
    rw [map_add,Submodule.projection_apply_of_mem_left hc hx,
      Submodule.projection_apply_of_mem_right hc hw,add_zero,map_add,map_add,
      Submodule.projection_apply_of_mem_left hc (hu g hg u hx),
      Submodule.projection_apply_of_mem_right hc (ht g hg w hw),add_zero]
  exact ⟨⟨P,hp⟩,Submodule.projection_apply_mem hc,fun _ => Submodule.projection_apply_of_mem_left hc⟩

theorem Respects.extend [Finite V] (hs : Semisimple ρ H) (hu : StableOn ρ H U)
    {f : End F V} (hf : Respects ρ ρ H U f) :
    ∃ A : ρ.intertwiners H, ∀ x ∈ U, A.val x = f x := by
  obtain ⟨P,hP,hfix⟩ := project hs hu
  have hp : f.comp P.val ∈ ρ.intertwiners H := by
    apply (ρ.intertwines_iff H _).mpr
    intro g hg
    apply LinearMap.ext
    intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.comp_apply,LinearMap.comp_apply,
        ← hf g hg _ (hP x)]
    exact congrArg f (LinearMap.congr_fun ((ρ.intertwines_iff _ _).mp P.property _ hg) x)
  exact ⟨⟨_,hp⟩,fun _ hx => congrArg f (hfix _ hx)⟩

def Fully (ρ : LinearRight F G V) (H : Subgroup G) (U : Submodule F V) : Prop :=
  ∀ A : ρ.intertwiners H, ∀ x ∈ U, A.val x ∈ U

/-- A stable complement to a fully invariant subspace is fully invariant.
Any nonzero map back would split on a simple constituent. -/
theorem Fully.complement [Finite V] (hs : Semisimple ρ H) (hf : Fully ρ H U)
    (hw : StableOn ρ H W) (hd : U ⊓ W = ⊥) (A : ρ.intertwiners H)
    (ha : ∀ w ∈ W, A.val w ∈ U) : ∀ w ∈ W, A.val w = 0 := by
  let K := W ⊓ A.val.ker
  have hk : StableOn ρ H K := (respects_of_mem A.property).ker hw
  obtain ⟨T,ht,h₁,h₂⟩ := hs.complement hk
  have hi : Set.InjOn A.val ((W ⊓ T : Submodule F V) : Set V) := by
    intro x hx y hy he
    apply sub_eq_zero.mp
    apply (Submodule.eq_bot_iff _).mp h₁
    exact ⟨⟨W.sub_mem hx.1 hy.1,LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])⟩,
        T.sub_mem hx.2 hy.2⟩
  have h := hw.inf ht
  have hA : Respects ρ ρ H (W ⊓ T) A.val := respects_of_mem A.property
  obtain ⟨b,hb,he,_⟩ := hA.reverse h hi
  obtain ⟨B,hB⟩ := hb.extend hs (hA.map h)
  intro w hw'
  obtain ⟨k,hk',t,ht',rfl⟩ := Submodule.mem_sup.mp (h₂.ge (show w ∈ ⊤ from trivial))
  have hm : t ∈ W ⊓ T := ⟨(W.add_mem_iff_right hk'.1).mp hw',ht'⟩
  have hbt : B.val (A.val t) = t := (hB _ ⟨t,hm,rfl⟩).trans (he t hm)
  have htu : t ∈ U := hbt ▸ hf B _ (ha _ hm.1)
  have hz := (Submodule.eq_bot_iff _).mp hd t ⟨htu,hm.1⟩
  rw [hz,add_zero]
  exact hk'.2

theorem Fully.central [Finite V] (hs : Semisimple ρ H) (hu : StableOn ρ H U)
    (hf : Fully ρ H U) :
    ∃ P : ρ.intertwiners H, IsIdempotentElem P ∧ (∀ A, P * A = A * P) ∧
      (∀ x, P.val x ∈ U) ∧ (∀ x ∈ U, P.val x = x) := by
  obtain ⟨P,hP,hfix⟩ := project hs hu
  have hi : IsIdempotentElem P := Subtype.ext (LinearMap.ext fun v => hfix _ (hP v))
  refine ⟨P,hi,fun A => ?_,hP,hfix⟩
  have hk : StableOn ρ H P.val.ker := by
    simpa only [top_inf_eq] using (respects_of_mem (U := ⊤) P.property).ker
      (fun _ _ _ _ => Submodule.mem_top)
  have hd : U ⊓ P.val.ker = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv =>
    (hfix _ hv.1).symm.trans (LinearMap.mem_ker.mp hv.2)
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have hm : v - P.val v ∈ P.val.ker := LinearMap.mem_ker.mpr (by
    rw [map_sub,hfix _ (hP _),sub_self])
  have hz := hf.complement hs hk hd (P*A) (fun _ _ => hP _) _ hm
  change P.val (A.val (v-P.val v)) = 0 at hz
  rw [map_sub,map_sub,hfix _ (hf A _ (hP v))] at hz
  exact sub_eq_zero.mp hz

end GI.Abelian.Types
