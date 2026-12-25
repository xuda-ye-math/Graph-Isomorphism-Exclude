module

public import GIReduce.Bound.Ordinary.Elementary.Source
public import GITheory.Abelian.Types.Kernels

@[expose] public section

/-!
# Restricting a simple subquotient to the sum of supporting pieces

Suppose a family of subspaces is permuted by the full group and
contains all differences for a specified subgroup in its sum. A
simple subquotient active on that subgroup already occurs in the
sum. This does not require independence or complete reducibility
of the original family.
-/

namespace GI.Vector.Affine.Frame.Source

open GI.FiniteAlgebra GI.Abelian.Types

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M N : Frame.{0,0} p P d} (A : M.Source N)
    {H : Subgroup N.G} {I : Type}

def ambient : LinearRight (ZMod p) N.G M.V where
  act g := M.action.act (A.embed g)
  act_one x := by rw [map_one,M.action.act_one]
  act_mul g h x := by rw [map_mul,M.action.act_mul]

theorem stable (H : Subgroup N.G) : StableOn A.ambient H A.part := by
  intro g _ x hx
  obtain ⟨y,hy,_⟩ := A.carry g ⟨x,hx⟩
  exact hy.symm ▸ y.property

theorem extension :
    ∃ f : M.V →ₗ[ZMod p] N.V, Respects A.ambient N.action ⊤ A.part f ∧ A.part.map f = ⊤ := by
  obtain ⟨f,hf⟩ := A.project.exists_extend
  have he (x : A.part) : f x.val = A.project x := LinearMap.congr_fun hf x
  refine ⟨f,?_,top_unique ?_⟩
  · intro g _ x hx
    let u : A.part := ⟨x,hx⟩
    obtain ⟨y,hy,hc⟩ := A.carry g u
    change f (M.action.act _ u.val) = N.action.act g (f u.val)
    rw [hy,he y,he u,hc]
  · intro y _
    obtain ⟨x,rfl⟩ := A.onto y
    exact ⟨x.val,x.property,he x⟩

theorem in_sum (hs : N.action.Simple) (ha : ¬ Kills N.action H)
    (S : Submodule (ZMod p) M.V) (ht : StableOn A.ambient ⊤ S)
    (hd : ∀ g ∈ H, ∀ x, A.ambient.act g x - x ∈ S) :
    Section A.ambient S N.action H := by
  obtain ⟨f,hf,he⟩ := A.extension
  let T := A.part ⊓ S
  have hT : StableOn A.ambient ⊤ T := (A.stable _).inf ht
  have hR : Respects A.ambient N.action ⊤ T f := hf.mono inf_le_left
  refine ⟨T,inf_le_right,fun g _ => hT g (Subgroup.mem_top _),f,
    fun g _ => hR g (Subgroup.mem_top _),?_⟩
  have hm := hR.map hT
  apply (hs (T.map f) (fun g _ ⟨v,hv,h⟩ => h ▸ hm g (Subgroup.mem_top _) v hv)).resolve_left
  intro hz
  apply ha
  intro g hg v
  obtain ⟨x,hx,rfl⟩ := he.ge (show v ∈ ⊤ from trivial)
  have hh : A.ambient.act g x - x ∈ T :=
    ⟨A.part.sub_mem (A.stable _ g hg x hx) hx,hd g hg x⟩
  have hzero : f (A.ambient.act g x - x) = 0 :=
    hz.le ⟨_,hh,rfl⟩
  rwa [map_sub,hf g (Subgroup.mem_top _) x hx,sub_eq_zero] at hzero

def layer (H : Subgroup N.G) (hs : N.action.Simple) (ha : ¬ Kills N.action H)
    (piece : I → Submodule (ZMod p) M.V) (slots : RightAction N.G I)
    (hc : ∀ i, StableOn A.ambient H (piece i))
    (hm : ∀ i g, (piece i).map (A.ambient.act g) = piece (slots.act i g))
    (hd : ∀ g ∈ H, ∀ x, A.ambient.act g x - x ∈ ⨆ i, piece i) :
    GI.Abelian.Types.Layer A.ambient N.action H I where
  piece := piece
  slots := slots
  stable := hc
  moves := hm
  source := A.in_sum hs ha _ (by
    intro g _ x hx
    suffices h : (⨆ i, piece i).map (A.ambient.act g) ≤ ⨆ i, piece i from h ⟨x,hx,rfl⟩
    rw [Submodule.map_iSup]
    exact iSup_le fun i => (hm i g).le.trans (le_iSup _ _)) hd

end GI.Vector.Affine.Frame.Source
