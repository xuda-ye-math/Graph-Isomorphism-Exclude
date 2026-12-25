module

public import GIReduce.Bound.Ordinary.Elementary.AdjointFlag

@[expose] public section

/-!
# A simple adjoint section factors through two transitive images

On a detected block, a group element in both orbit kernels acts
as the identity on the chosen domain and value quotients. Hence
the difference from the original operator lies in the invisible
part of the block. Simplicity makes this test decisive on the
entire adjoint section.
-/

namespace GI.Vector.Source.Origin

open GI.FiniteAlgebra GI.Vector.Affine GI.Abelian.Types Module

variable {p : ℕ} [Fact p.Prime] {H D V X W : Type} [Group H] [Group D]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) D V} {σ : LinearRight (ZMod p) D W}
    (S : Origin H ρ) (π : H →* Equiv.Perm X)
    (A : Submodule (ZMod p) (End (ZMod p) V)) (hA : StableOn ρ.onEnd ⊤ A)
    (x y : X) (l m : List X)

include hA in
theorem invisible (g : S.carrier) (hx : g ∈ (S.atPoint π x).ker)
    (hy : g ∈ (S.atPoint π y).ker) (T : End (ZMod p) V) (hT : T ∈ S.block π A x l m) :
    ρ.onEnd.act (S.target g) T - T ∈ S.block π A x l (y::m) := by
  have hd := S.block_stable π A hA x l m (S.target g) (Subgroup.mem_top _) T hT
  refine ⟨(S.domain π A (x::l)).sub_mem hd.1 hT.1,?_⟩
  intro v hv
  have hi := S.difference π l x g⁻¹ ((S.atPoint π x).ker.inv_mem hx) v hv
  have he := hT.1.2 _ hi
  rw [Submodule.mem_bot,map_sub,sub_eq_zero,map_inv] at he
  rw [LinearMap.sub_apply,ρ.onEnd_apply,he]
  exact S.difference π m y g hy _ (hT.2 _ hv)

variable (f : End (ZMod p) V →ₗ[ZMod p] W)
    (hf : Respects ρ.onEnd σ ⊤ A f)

include hA hf in
theorem both_kill (hs : σ.Simple) (h₁ : (S.block π A x l m).map f ≠ ⊥)
    (h₂ : (S.block π A x l (y::m)).map f = ⊥) :
    (S.atPoint π x).ker ⊓ (S.atPoint π y).ker ≤ (σ.left.comp S.target).ker := by
  have hb : S.block π A x l m ≤ A := inf_le_left.trans inf_le_left
  have hu := (hf.mono hb).map (S.block_stable π A hA x l m)
  have he : (S.block π A x l m).map f = ⊤ :=
    (hs _ (fun g _ ⟨v,hv,h⟩ => h ▸ hu g (Subgroup.mem_top _) v hv)).resolve_left h₁
  rintro g ⟨hx,hy⟩
  apply (σ.left_eq_one (S.target g)).mpr
  intro w
  obtain ⟨T,hT,rfl⟩ := he.ge (Submodule.mem_top (x := w))
  have hd := S.invisible π A hA x y l m g hx hy T hT
  have hz : f (ρ.onEnd.act (S.target g) T - T) = 0 := h₂.le ⟨_,hd,rfl⟩
  rwa [map_sub,hf (S.target g) (Subgroup.mem_top _) T (hb hT),sub_eq_zero] at hz

theorem two_orbits [Finite X] [Nontrivial W] (hπ : Function.Injective π) (hs : σ.Simple)
    (ht : Section ρ.onEnd ⊤ σ ⊤) :
    ∃ x y, (S.atPoint π x).ker ⊓ (S.atPoint π y).ker ≤ (σ.left.comp S.target).ker := by
  classical
  let := Fintype.ofFinite X
  let r := (Finset.univ : Finset X).toList
  have hr (x : X) : x ∈ r := by simp [r]
  obtain ⟨U,_,hU,t,ht,hu⟩ := ht
  obtain ⟨x,l,hx,hl⟩ := S.first_jump π U t hπ r hr (hu.symm ▸ top_ne_bot)
  obtain ⟨y,m,hy,hm⟩ := S.second_jump π U t hπ r hr x l hx hl
  exact ⟨x,y,S.both_kill π U hU x y l m t ht hs hy hm⟩

end GI.Vector.Source.Origin
