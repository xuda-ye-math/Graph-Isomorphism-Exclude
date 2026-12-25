module

public import GITheory.LogSquared.Exceptional.Torus
public import GITheory.Group.Height.Outer.Geck.Bruhat.Action
public import GITheory.Group.Height.Outer.Geck.Torus.Permutation

@[expose] public section

/-!
# Transport of the root action along automorphisms of the Borel pair
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

variable {G ι : Type*} [Group G] (D : Datum G ι)
    {A : Subgroup (MulAut G)} (P : PermutesRoots A D.X)
    (inj : Function.Injective D.X)

def roots : A →* Equiv.Perm ι :=
  MonoidHom.mk' (fun a => (Equiv.ofInjective D.X inj).symm.permCongr (P.permutation a))
    (by
      intro a b
      apply Equiv.ext
      intro i
      simp [Equiv.permCongr_apply,Equiv.Perm.mul_apply])

theorem roots_apply (a : A) (i : ι) :
    D.X (roots D P inj a i) = (D.X i).map a.val.toMonoidHom := by
  let e := Equiv.ofInjective D.X inj
  exact congrArg Subtype.val (e.apply_symm_apply (P.permutation a (e i)))

variable (h : D.ActionLaws) (sep : D.Separated) (hu : ∀ a : A, D.U.map a.val.toMonoidHom = D.U)
    (hn : normalizer (D.H : Set G) = D.N) (ht : ∀ a : A, D.H.map a.val.toMonoidHom = D.H)

include sep hu in
theorem positive (a : A) (i : ι) :
    D.pos (roots D P inj a i) ↔ D.pos i := by
  constructor
  · intro hi
    apply D.positive_of_le sep
    have he := D.X_le_U hi
    rw [roots_apply,← hu a] at he
    exact (map_le_map_iff_of_injective a.val.injective).mp he
  intro hi
  apply D.positive_of_le sep
  rw [roots_apply]
  exact (map_mono (D.X_le_U hi)).trans (hu a).le

def onNormal (a : A) (n : D.N) : D.N :=
  ⟨a.val n.val,by
    have he : D.N.map a.val.toMonoidHom = D.N := by
      rw [← hn,map_equiv_normalizer_eq,ht]
    exact he.le (mem_map_of_mem _ n.property)⟩

include h in
theorem intertwine (a : A) (n : D.N) (i : ι) :
    D.σ (onNormal D hn ht a n) (roots D P inj a i) = roots D P inj a (D.σ n i) := by
  apply inj
  rw [← h.action,roots_apply,roots_apply,← h.action,map_conjSub]
  rfl

end GI.LogSquared.Exceptional
end

