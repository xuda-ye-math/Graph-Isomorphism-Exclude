module

public import GITheory.Abelian.Types.Dimension

@[expose] public section

/-!
# Occurrence as a simple subquotient

The local layer need not be semisimple. An occurrence consists of a stable
subspace and an equivariant map onto a simple representative. The support of
a sum is the union of the supports, even for sums that are not direct.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable {M : Type*} [AddCommGroup M] [Module F M] {σ : LinearRight F G M}
    {A B S T : Submodule F M} {f : M →ₗ[F] V}

/-- Enlarge the domain by a stable space on which the map must vanish. -/
theorem Respects.enlarge (h : Respects σ ρ H A f) (ha : StableOn σ H A)
    (hb : StableOn σ H B) (hk : A ⊓ B ≤ f.ker) :
    ∃ t : M →ₗ[F] V, Respects σ ρ H (A ⊔ B) t ∧ B ≤ t.ker ∧
      (A ⊔ B).map t = A.map f := by
  let q : (M × M) →ₗ[F] M := LinearMap.coprod LinearMap.id LinearMap.id
  let a : (M × M) →ₗ[F] V := f.comp (LinearMap.fst F M M)
  have he : (A.prod B) ⊓ q.ker ≤ a.ker := by
    rintro ⟨x,y⟩ hx
    have hxy : x + y = 0 := hx.2
    have hxb : x ∈ B := (eq_neg_of_add_eq_zero_left hxy).symm ▸ B.neg_mem hx.1.2
    exact hk (show x ∈ A ⊓ B from ⟨hx.1.1,hxb⟩)
  obtain ⟨t,ht⟩ := Types.factor he
  have hp (x : M) (hx : x ∈ A) (y : M) (hy : y ∈ B) : t (x+y) = f x :=
    ht (x,y) ⟨hx,hy⟩
  refine ⟨t,?_,?_,?_⟩
  · intro g hg z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,hp _ (ha g hg x hx) _ (hb g hg y hy),hp _ hx _ hy,h g hg x hx]
  · intro y hy
    exact LinearMap.mem_ker.mpr (by simpa using hp _ A.zero_mem _ hy)
  · apply le_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨x,hx,(hp _ hx _ hy).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,(show A ≤ A ⊔ B from le_sup_left) hx,by simpa using hp _ hx _ B.zero_mem⟩

variable [Finite V]

def Occurs (σ : LinearRight F G M) (S : Submodule F M) (a : Index ρ H) : Prop :=
  ∃ A ≤ S, StableOn σ H A ∧ ∃ f : M →ₗ[F] V, Respects σ ρ H A f ∧ A.map f = simple a

variable {a : Index ρ H}

theorem Occurs.mono (h : Occurs σ S a) (hle : S ≤ T) : Occurs σ T a := by
  obtain ⟨A,hA,ha,hf⟩ := h
  exact ⟨A,hA.trans hle,ha,hf⟩

theorem Occurs.nonzero (h : Occurs σ S a) : S ≠ ⊥ := by
  obtain ⟨A,hA,_,f,_,he⟩ := h
  intro hz
  rw [hz,le_bot_iff] at hA
  exact (simple_spec a).1.nonzero (he.symm.trans (by rw [hA,Submodule.map_bot]))

theorem Occurs.bound [FiniteDimensional F M] (h : Occurs σ S a) :
    degree a ≤ finrank F S := by
  obtain ⟨A,hA,_,f,_,he⟩ := h
  have heq : (f.comp A.subtype).range = simple a := by
    rw [LinearMap.range_comp,Submodule.range_subtype,he]
  exact (congrArg (fun T : Submodule F V => finrank F T) heq).ge.trans
    ((LinearMap.finrank_range_le _).trans (Submodule.finrank_mono hA))

theorem loses (h : Respects σ ρ H A f) (ha : StableOn σ H A) (he : A.map f = simple a)
    (hb : StableOn σ H B) (hn : ¬ Occurs σ B a) : A ⊓ B ≤ f.ker := by
  have hi : (A ⊓ B).map f ≤ simple a := (Submodule.map_mono inf_le_left).trans he.le
  have hs := ha.inf hb
  have hi' := (simple_spec a).1.minimal _ ((h.mono inf_le_left).map hs) hi
  have hz := hi'.resolve_right (fun he' => hn ⟨_,inf_le_right,hs,f,h.mono inf_le_left,he'⟩)
  exact Submodule.map_le_iff_le_comap.mp hz.le

theorem occurs_sup (ht : StableOn σ H T) (hb : StableOn σ H B) :
    Occurs σ (T ⊔ B) a ↔ Occurs σ T a ∨ Occurs σ B a := by
  refine ⟨?_,fun h => h.elim (fun x => x.mono le_sup_left) (fun x => x.mono le_sup_right)⟩
  rintro ⟨A,hA,ha,f,hf,he⟩
  apply or_iff_not_imp_right.mpr
  intro hn
  obtain ⟨t,ht',hk,hm⟩ := hf.enlarge ha hb (loses hf ha he hb hn)
  refine ⟨T ⊓ (A ⊔ B),inf_le_left,ht.inf (ha.sup hb),t,ht'.mono inf_le_right,?_⟩
  have he' := hm.trans he
  apply le_antisymm ((Submodule.map_mono inf_le_right).trans he'.le)
  intro v hv
  obtain ⟨x,hx,rfl⟩ := he'.ge hv
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ((sup_le hA le_sup_right) hx)
  have hym : y ∈ A ⊔ B :=
    ((A ⊔ B).add_mem_iff_left (show z ∈ A ⊔ B from (show B ≤ A ⊔ B from le_sup_right) hz)).mp hx
  exact ⟨y,⟨hy,hym⟩,by rw [map_add,LinearMap.mem_ker.mp (hk hz),add_zero]⟩

end GI.Abelian.Types
