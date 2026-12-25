module

public import GITheory.Abelian.Types.Dimension

@[expose] public section

/-!
# A homogeneous action as a direct sum of one simple module

Each step removes one simple constituent, using an equivariant complement
in the original space. The resulting linear equivalence is equivariant over
the original field, even when the subgroup order is divisible by its
characteristic.
-/

noncomputable section

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable [Finite V]

abbrev model (a : Index ρ H) := restrict (simple_spec a).1.stable
abbrev component (a : Index ρ H) := restrict (part_stable a)

/-- A list of copies of a single simple model, embedded together in `V`. -/
def Copies (a : Index ρ H) (T : Submodule F V) : Prop :=
  ∃ n : ℕ, ∃ f : (Fin n → simple a) →ₗ[F] V,
    Function.Injective f ∧ f.range = T ∧
      ∀ (g : H) x, f (fun i => (model a).act g (x i)) = ρ.act g.val (f x)

theorem copies_zero (a : Index ρ H) : Copies a ⊥ :=
  ⟨0,0,fun _ _ _ => Subsingleton.elim _ _,LinearMap.range_eq_bot.mpr rfl,
    fun _ _ => (map_zero _).symm⟩

theorem embed_copy (hs : Semisimple ρ H) (a : Index ρ H)
    (hu : Constituent ρ H U) (hle : U ≤ part a) :
    ∃ e : simple a →ₗ[F] V, Function.Injective e ∧ e.range = U ∧
      ∀ (g : H) x, e ((model a).act g x) = ρ.act g.val (e x) := by
  obtain ⟨A,hA⟩ := isotypic hs a (simple_spec a).1 (simple_spec a).2 hu hle
  have hi := (respects_of_mem A.property).injective (simple_spec a).1
    (hA.symm ▸ hu.nonzero)
  refine ⟨A.val.comp (simple a).subtype,
    fun x y he => Subtype.ext (hi x.property y.property he),?_,?_⟩
  · rw [LinearMap.range_comp,Submodule.range_subtype,hA]
  · exact fun g x => respects_of_mem (U := simple a) A.property _ g.property x.val x.property

theorem Copies.add {a : Index ρ H} (h : Copies a W) (hd : U ⊓ W = ⊥)
    (e : simple a →ₗ[F] V) (hi : Function.Injective e) (he : e.range = U)
    (hg : ∀ (g : H) x, e ((model a).act g x) = ρ.act g.val (e x)) :
    Copies a (U ⊔ W) := by
  obtain ⟨n,f,hf,hr,ht⟩ := h
  let q : (Fin (n+1) → simple a) →ₗ[F] V := {
    toFun x := e (x 0) + f (fun i => x i.succ)
    map_add' x y := by
      change e (x 0 + y 0) + f ((fun i => x (Fin.succ i)) + fun i => y (Fin.succ i)) = _
      rw [map_add,map_add]
      abel
    map_smul' c x := by
      change e (c • x 0) + f (c • fun i => x (Fin.succ i)) = _
      rw [map_smul,map_smul,smul_add]
      rfl }
  refine ⟨n+1,q,?_,?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have h0 : e (x 0) + f (fun i => x i.succ) = 0 := hx
    have hx₀ : e (x 0) = 0 := (Submodule.eq_bot_iff _).mp hd _
      ⟨he.le ⟨_,rfl⟩,(eq_neg_of_add_eq_zero_left h0).symm ▸ W.neg_mem (hr.le ⟨_,rfl⟩)⟩
    rw [hx₀,zero_add] at h0
    have hxs : (fun i : Fin n => x i.succ) = 0 := hf (h0.trans (map_zero f).symm)
    funext i
    exact Fin.cases (hi (hx₀.trans (map_zero e).symm)) (fun j => congrFun hxs j) i
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,he.le ⟨x 0,rfl⟩,_,hr.le ⟨fun i => x i.succ,rfl⟩,rfl⟩
    · intro v hv
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨x,rfl⟩ := he.ge hx
      obtain ⟨y,rfl⟩ := hr.ge hy
      exact ⟨Fin.cons x y,by simp [q]⟩
  · intro g x
    change e ((model a).act g (x 0)) + f (fun i => (model a).act g (x i.succ)) =
      ρ.act g.val (e (x 0) + f (fun i => x i.succ))
    rw [hg,ht g (fun i => x i.succ),map_add]

theorem copies (hs : Semisimple ρ H) (a : Index ρ H) {T : Submodule F V}
    (ht : StableOn ρ H T) (hle : T ≤ part a) : Copies a T := by
  by_cases hz : T = ⊥
  · rw [hz]
    exact copies_zero a
  obtain ⟨U,hu,hU⟩ := ht.contains hz
  obtain ⟨K,hk,hd,he⟩ := hs.complement hu.stable
  have hi : U ⊓ (K ⊓ T) = ⊥ := by rw [← inf_assoc,hd,bot_inf_eq]
  have hp : K ⊓ T < T := lt_of_le_of_ne inf_le_right fun e =>
    hu.nonzero (bot_unique ((le_inf (hU.trans (e.ge.trans inf_le_left)) le_rfl).trans
      (inf_comm _ _).le |>.trans hd.le))
  have hW := copies hs a (hk.inf ht) (inf_le_right.trans hle)
  obtain ⟨e,hi',hr,hg⟩ := embed_copy hs a hu (hU.trans hle)
  have h₁ := hW.add hi e hi' hr hg
  rwa [← sup_inf_assoc_of_le K hU,he,top_inf_eq] at h₁
termination_by finrank F T
decreasing_by exact Submodule.finrank_lt_finrank_of_lt hp

theorem homogeneous (hs : Semisimple ρ H) (a : Index ρ H) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : (Fin n → simple a) ≃ₗ[F] part a,
      ∀ (g : H) x, e (fun i => (model a).act g (x i)) = (component a).act g (e x) := by
  obtain ⟨n,f,hi,hr,hg⟩ := copies hs a (part_stable a) le_rfl
  have hp : 0 < n := by
    by_contra! hz
    have hz' : n = 0 := by omega
    subst n
    exact part_nonzero a (hr.symm.trans (LinearMap.range_eq_bot.mpr
      (LinearMap.ext fun x => (congrArg f (Subsingleton.elim x 0)).trans (map_zero _))))
  let t := f.codRestrict (part a) (fun x => hr.le ⟨x,rfl⟩)
  have hb : Function.Bijective t := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
    intro v
    obtain ⟨x,hx⟩ := hr.ge v.property
    exact ⟨x,Subtype.ext hx⟩
  exact ⟨n,hp,LinearEquiv.ofBijective t hb,fun g x => Subtype.ext (hg g x)⟩

end GI.Abelian.Types
