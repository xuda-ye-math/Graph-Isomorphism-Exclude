module

public import GITheory.LogSquared.Exceptional.Descent

@[expose] public section

/-!
# Automorphisms permute the simple roots and intertwine their reflections
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

variable {G ι : Type*} [Group G] (D : Datum G ι)
    {A : Subgroup (MulAut G)} (P : PermutesRoots A D.X)
    (inj : Function.Injective D.X)
    (h : Walls D) (sep : D.Separated) (hu : ∀ a : A, D.U.map a.val.toMonoidHom = D.U)
    (hn : normalizer (D.H : Set G) = D.N) (ht : ∀ a : A, D.H.map a.val.toMonoidHom = D.H)
    (hd : Descent D)
include h sep hu hn ht hd

theorem node_image (a : A) (i : D.simple) :
    ∃ j : D.simple, roots D P inj a i = j.val ∧
      D.σ (onNormal D hn ht a (D.rep i)) = D.σ (D.rep j) := by
  have hp := positive D P inj sep hu a
  apply single_inversion D h hd
  · rw [intertwine D P inj h.toActionLaws hn ht,h.flip,hp,h.sign]
    exact not_not.mpr (h.simple_pos i)
  · intro y hy hne
    obtain ⟨x,rfl⟩ := (roots D P inj a).surjective y
    rw [intertwine D P inj h.toActionLaws hn ht,hp]
    exact h.preserve i x ((hp x).mp hy) (fun e => hne (congrArg _ e))
  exact (hp _).mpr (h.simple_pos i)

def node (a : A) (i : D.simple) : D.simple :=
  ⟨roots D P inj a i, by
    obtain ⟨j,hj,_⟩ := node_image D P inj h sep hu hn ht hd a i
    rw [hj]
    exact j.property⟩

def nodes : A →* Equiv.Perm D.simple :=
  MonoidHom.mk' (fun a =>
    { toFun := node D P inj h sep hu hn ht hd a
      invFun := node D P inj h sep hu hn ht hd a⁻¹
      left_inv := fun i => Subtype.ext (by
        change roots D P inj a⁻¹ (roots D P inj a i) = i.val
        rw [map_inv]
        exact (roots D P inj a).symm_apply_apply _)
      right_inv := fun i => Subtype.ext (by
        change roots D P inj a (roots D P inj a⁻¹ i) = i.val
        rw [map_inv]
        exact (roots D P inj a).apply_symm_apply _) })
    (fun a b => Equiv.ext fun i => Subtype.ext (by
      change roots D P inj (a*b) i = roots D P inj a (roots D P inj b i)
      rw [map_mul,Equiv.Perm.mul_apply]))

theorem conjugate_rep (a : A) (i : D.simple) (x : ι) :
    D.σ (D.rep (nodes D P inj h sep hu hn ht hd a i)) (roots D P inj a x) =
    roots D P inj a (D.σ (D.rep i) x) := by
  obtain ⟨j,hj,he⟩ := node_image D P inj h sep hu hn ht hd a i
  rw [show nodes D P inj h sep hu hn ht hd a i = j from Subtype.ext hj,← he]
  exact intertwine D P inj h.toActionLaws hn ht a _ _

end GI.LogSquared.Exceptional
end

