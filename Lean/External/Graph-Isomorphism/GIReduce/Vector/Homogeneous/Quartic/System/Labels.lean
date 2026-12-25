module

public import GITheory.Vector.Homogeneous.Split.Grouping
public import GITheory.Vector.Homogeneous.Split.Restriction
public import GITheory.Group.Blocks.Search

@[expose] public section

/-!
# From normal restrictions to primitive label quotients

For a homogeneous kernel model, any nontrivial system of isotypic labels
for a normal subgroup is transitive already under the kernel. The ordinary
block search then produces a proper primitive quotient for the full group.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I J : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K B : Subgroup G} [B.Normal]

namespace Grouping

def individual (ρ : LinearRight F G V) (B : Subgroup G) [B.Normal] :
    Grouping ρ B (Types.Index ρ B) where
  τ := Types.action ρ B
  label := id
  onto := Function.surjective_id
  equivariant _ _ := rfl

theorem label_transitive [Finite V] (D : Model ρ K) (h : B ≤ K) :
    (Types.action ρ B).Transitive := by
  let S := (individual ρ B).system h
  intro a b
  obtain ⟨g,hg⟩ := D.transitive S a b
  exact ⟨g.val,hg⟩

variable {r : Setoid (Types.Index ρ B)}

def grouped (hr : (Types.action ρ B).Invariant r) :
    Grouping ρ B (Quotient r) where
  τ := (Types.action ρ B).onBlocks r hr
  label := Quotient.mk r
  onto := Quotient.mk_surjective
  equivariant _ _ := rfl

def rename (D : Grouping ρ B I) (e : I ≃ J) : Grouping ρ B J where
  τ := {
    act x g := e (D.τ.act (e.symm x) g)
    act_one x := by rw [D.τ.act_one,e.apply_symm_apply]
    act_mul x g h := by rw [e.symm_apply_apply,D.τ.act_mul] }
  label a := e (D.label a)
  onto := e.surjective.comp D.onto
  equivariant a g := by
    change e (D.label _) = e (D.τ.act (e.symm (e (D.label a))) g)
    rw [e.symm_apply_apply,D.equivariant]

theorem rename_move (D : Grouping ρ B I) (e : I ≃ J) (i : I) (g : G) :
    (D.rename e).τ.act (e i) g = e (D.τ.act i g) := by
  change e (D.τ.act (e.symm (e i)) g) = _
  rw [e.symm_apply_apply]

theorem primitive_rename (D : Grouping ρ B I) (e : I ≃ J) (hp : D.τ.Primitive) :
    (D.rename e).τ.Primitive := by
  have := hp.nontrivial
  refine ⟨?_, e.injective.nontrivial, ?_⟩
  · intro a b
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    obtain ⟨g,rfl⟩ := hp.transitive x y
    exact ⟨g,D.rename_move e x g⟩
  intro t ht
  let q := Setoid.comap e t
  have hq : D.τ.Invariant q := by
    intro x y h g
    change t (e (D.τ.act x g)) (e (D.τ.act y g))
    rw [← D.rename_move,← D.rename_move]
    exact ht h g
  rcases hp.partitions q hq with hb|htop
  · left
    apply bot_unique
    intro a b
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    intro h
    have hh : q x y := h
    rw [hb] at hh
    exact congrArg e (show x = y from hh)
  right
  apply Setoid.eq_top_iff.mpr
  intro a b
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  exact Setoid.eq_top_iff.mp htop x y

end Grouping
end GI.Vector.Homogeneous.Split
