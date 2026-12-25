module

public import GITheory.Group.Simple.Subnormal
public import GITheory.Group.Simple.Diagonal
public import GITheory.Group.Simple.Alternating.Natural

@[expose] public section

/-!
# Extending diagonal links

The derived subgroup projects onto every alternating coordinate. A
link between two of its coordinates is a bijection of letters. Normality
forces every element of the original group to respect this bijection.
Thus the graph of the bijection is visible already on ordered pairs.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv

variable {G X Y : Type*} [Group G] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem derived_image (a : G →* Perm X) (hx : 5 ≤ Nat.card X)
    (ha : alternatingGroup X ≤ a.range) :
    (commutator G).map a = alternatingGroup X := by
  rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top]
  refine le_antisymm ((Subgroup.commutator_mono le_top le_top).trans
    alternatingGroup.commutator_perm_le) ?_
  rw [← commutator_alternatingGroup_eq_self hx]
  exact Subgroup.commutator_mono ha ha

def onDerived (a : G →* Perm X) (ha : (commutator G).map a = alternatingGroup X) :
    commutator G →* alternatingGroup X :=
  (a.comp (commutator G).subtype).codRestrict _ (fun g => ha ▸
    (show a g.val ∈ (commutator G).map a from ⟨g.val,g.property,rfl⟩))

theorem onDerived_onto (a : G →* Perm X) (ha : (commutator G).map a = alternatingGroup X) :
    Function.Surjective (onDerived a ha) := by
  intro x
  obtain ⟨g,hg,he⟩ := (show x.val ∈ (commutator G).map a by rw [ha]; exact x.property)
  exact ⟨⟨g,hg⟩,Subtype.ext he⟩

theorem extend_link (a : G →* Perm X) (b : G →* Perm Y)
    {ha : (commutator G).map a = alternatingGroup X}
    {hb : (commutator G).map b = alternatingGroup Y}
    (hy : 4 ≤ Nat.card Y) (f : X ≃ Y)
    (h : ∀ u, f.altCongrHom (onDerived a ha u) = onDerived b hb u) :
    ∀ g x, f (a g x) = b g (f x) := by
  have hf (u : commutator G) (x : X) : f (a u.val x) = b u.val (f x) := by
    have he := congrArg (fun y : alternatingGroup Y => y.val (f x)) (h u)
    simp only [altCongrHom_apply_coe,permCongr_apply,symm_apply_apply] at he
    exact he
  intro g x
  let f' := ((a g).trans f).trans (b g).symm
  have he : f'.altCongrHom = f.altCongrHom := by
    apply MulEquiv.ext
    intro v
    obtain ⟨u,rfl⟩ := onDerived_onto a ha v
    rw [h]
    apply Subtype.ext
    ext y
    obtain ⟨z,rfl⟩ := f'.surjective y
    rw [altCongrHom_apply_coe,permCongr_apply,symm_apply_apply]
    change f' (a u.val z) = b u.val (f' z)
    let w : commutator G :=
      ⟨g*u.val*g⁻¹,Subgroup.Normal.conj_mem _ u.property g⟩
    have hw := hf w (a g z)
    dsimp only [w] at hw
    simp only [map_mul,map_inv,Perm.mul_apply,Perm.inv_def,symm_apply_apply] at hw
    exact (b g).symm_apply_eq.mpr hw
  have := congrArg (fun p : X ≃ Y => p x) (Alternating.relabel_unique hy he)
  exact (b g).symm_apply_eq.mp this

end GI.Auxiliary.SingleExponential.Coloring
