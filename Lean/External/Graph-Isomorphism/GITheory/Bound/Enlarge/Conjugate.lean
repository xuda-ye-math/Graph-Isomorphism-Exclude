module

public import GITheory.Bound.Enlarge.Independent

@[expose] public section

/-!
# Conjugating patches in the enlargement

An enlarged element moves the patch to the transported row. On a
single patch conjugation depends only on its value on the source
row, hence agrees with conjugation by an original element.
-/

namespace GI.Faithful.Linked.Projection

variable {G Q I X : Type*} [Group G] [Group Q] [DecidableEq I] (P : Projection G Q I X)

omit [DecidableEq I] in
theorem conjugate_value (g : P.hull) (y : P.read.ker) (x : X) :
    P.value (MulAut.conjNormal g y).val (P.value g x) = P.value g (P.value y.val x) := by
  rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply]
  exact congrArg (fun z => P.value g (P.value y.val z)) ((P.value g).symm_apply_apply x)

theorem patch_conj (i : I) (g : P.hull) (y : P.read.ker) :
    P.patch (P.rows (P.read g) i) (MulAut.conjNormal g y) =
      MulAut.conjNormal g (P.patch i y) := by
  apply P.kernel_ext
  intro z
  obtain ⟨x,rfl⟩ := (P.value g).surjective z
  rw [P.conjugate_value]
  by_cases h : P.owner x = i
  · rw [P.patch_inside i y h,P.patch_inside _ _ (by rw [P.value_moves,h]),P.conjugate_value]
  rw [P.patch_outside i y h,P.patch_outside _ _ (by
    rw [P.value_moves]
    exact fun he => h ((P.rows (P.read g)).injective he))]

theorem replay_conj (i : I) (g : P.hull) (y : P.read.ker) :
    ∃ u : G, MulAut.conjNormal g (P.patch i y) =
      MulAut.conjNormal (P.lift u) (P.patch i y) := by
  obtain ⟨u,ht,he⟩ := P.replay g i
  refine ⟨u,?_⟩
  rw [← P.patch_conj,← P.patch_conj,P.read_lift,ht,P.patch_eq]
  intro z hz
  obtain ⟨x,rfl⟩ := (P.value g).surjective z
  rw [P.value_moves] at hz
  have hx := (P.rows (P.read g)).injective hz
  have hy : P.owner (P.value y.val x) = i := (P.enlarged.stays y x).trans hx
  have hw : P.value g x = P.value (P.lift u) x := (he _ hx).symm
  rw [P.conjugate_value,hw,P.conjugate_value,P.value_lift,he _ hy]

end GI.Faithful.Linked.Projection
