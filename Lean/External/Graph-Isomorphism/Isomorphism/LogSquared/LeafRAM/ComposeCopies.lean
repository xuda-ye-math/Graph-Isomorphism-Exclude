module

public import Isomorphism.LogSquared.LeafRAM.OneCopy

@[expose] public section

/-! # Restricting a lifted action and composing two subquotients -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

namespace GI.Vector.Source

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {H D E V W I : Type} [Group H] [Group D] [Group E]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) D V} {σ : LinearRight (ZMod p) E W}

namespace Copies
variable {J K Y : Type} [Group K] [AddCommGroup Y] [Module (ZMod p) Y]
    {τ : LinearRight (ZMod p) K Y}
    (C : Copies I ρ σ) (T : Copies J σ τ)

def rows (j : J) : (J × I → V) →ₗ[ZMod p] (I → V) where
  toFun x i := x (j,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def grouped : (J × I → V) →ₗ[ZMod p] (J → W) :=
  LinearMap.pi fun j => C.project.comp (rows j)

def nested : Submodule (ZMod p) (J × I → V) where
  carrier := {x | (∀ j, rows (p := p) j x ∈ C.domain) ∧ C.grouped x ∈ T.domain}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨fun j => by rw [map_add]; exact C.domain.add_mem (a j) (c j),
      by rw [map_add]; exact T.domain.add_mem b d⟩
  smul_mem' := by
    rintro a x ⟨h,l⟩
    exact ⟨fun j => by rw [map_smul]; exact C.domain.smul_mem _ (h j),
      by rw [map_smul]; exact T.domain.smul_mem _ l⟩

theorem follows_comp {d : D} {e : E} {k : K} (h : Follows ρ σ C.domain C.project d e)
    (u : Follows σ τ T.domain T.project e k) :
    Follows ρ τ (C.nested T) (T.project.comp C.grouped) d k := by
  intro x hx
  have prod : C.grouped (fun i => ρ.act d (x i)) = fun j => σ.act e (C.grouped x j) :=
    funext fun j => (h _ (hx.1 j)).2
  have qa := u _ hx.2
  refine ⟨⟨fun j => (h _ (hx.1 j)).1,prod.symm ▸ qa.1⟩,?_⟩
  rw [LinearMap.comp_apply,prod]
  exact qa.2

/-- The intermediate representation need not be simple. The product index
records a separate copy for each coordinate of each intermediate row. -/
noncomputable def compose : Copies (J × I) ρ τ where
  domain := C.nested T
  project := T.project.comp C.grouped
  onto := by
    apply top_unique
    intro y hy
    obtain ⟨v,hv,rfl⟩ := T.onto.ge hy
    have pick (j : J) : ∃ w ∈ C.domain, C.project w = v j :=
      C.onto.ge (Submodule.mem_top (x := v j))
    choose w hw q using pick
    let x := fun i : J × I => w i.1 i.2
    have e : C.grouped x = v := funext q
    exact ⟨x,⟨hw,e.symm ▸ hv⟩,congrArg T.project e⟩
  lift := by
    intro k
    obtain ⟨e,he,hi⟩ := T.lift k
    obtain ⟨d,hd,hj⟩ := C.lift e
    exact ⟨d,C.follows_comp T hd he,C.follows_comp T hj hi⟩

/-- Restriction and passage to an image are handled by the same
conjugating elements. They need not assemble to a section homomorphism. -/
noncomputable def direct (U : Submodule (ZMod p) V) (f : V →ₗ[ZMod p] W) (onto : U.map f = ⊤)
    (lift : ∀ e : E, ∃ d : D, ∀ x ∈ U,
      (ρ.act d x ∈ U ∧ f (ρ.act d x) = σ.act e (f x)) ∧
      (ρ.act d⁻¹ x ∈ U ∧ f (ρ.act d⁻¹ x) = σ.act e⁻¹ (f x))) :
    Copies Unit ρ σ where
  domain := U.comap (LinearMap.proj ())
  project := f.comp (LinearMap.proj ())
  onto := by
    apply top_unique
    intro y hy
    obtain ⟨v,hv,rfl⟩ := onto.ge hy
    exact ⟨fun _ => v,hv,rfl⟩
  lift := by
    intro e
    obtain ⟨d,hd⟩ := lift e
    exact ⟨d,fun x hx => (hd (x ()) hx).1,fun x hx => (hd (x ()) hx).2⟩

end Copies

end GI.Vector.Source
