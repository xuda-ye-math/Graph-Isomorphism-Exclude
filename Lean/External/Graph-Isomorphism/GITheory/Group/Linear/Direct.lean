module

public import GITheory.Group.Linear.Transport

@[expose] public section

/-!
# Direct sum of the common kernels

To eliminate one summand from a zero sum while retaining a chosen
different summand, apply a separating operator. After induction every
summand except the eliminated one is zero. The sum spans the whole
space since it is nonzero and invariant under the original group.
-/

namespace GI.Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem independent_of_separation {ι : Type*} (U : ι → Submodule K V)
    (sep : ∀ i j, i ≠ j → ∃ f : Module.End K V,
      (∀ l, ∀ x ∈ U l, f x ∈ U l) ∧
      (∀ x ∈ U j, f x = 0) ∧ (∀ x ∈ U i, f x = 0 → x = 0))
    (s : Finset ι) (x : ι → V) (hx : ∀ i, x i ∈ U i)
    (he : ∑ i ∈ s, x i = 0) : ∀ i ∈ s, x i = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at he
    have hother : ∀ i ∈ s, x i = 0 := by
      intro i hi
      obtain ⟨f,hf,hj',hi'⟩ := sep i j (fun hij => hj (hij ▸ hi))
      have hsum := congrArg f he
      rw [map_add,hj' _ (hx j),zero_add,map_sum,map_zero] at hsum
      exact hi' _ (hx i) (ih (fun k => f (x k)) (fun k => hf _ _ (hx k)) hsum i hi)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · rwa [Finset.sum_eq_zero hother,add_zero] at he
    exact hother i hi'

namespace Operators

variable {H : Subgroup (V ≃ₗ[K] V)} (S : Operators H)
  {t : ℕ} (e : Fin t ≃ S.pieces)

def add : (∀ i, S.space (e i)) →ₗ[K] V where
  toFun x := ∑ i, (x i).val
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

theorem add_injective : Function.Injective (S.add e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hr := independent_of_separation (fun i => S.space (e i)) (by
    intro i j hne
    obtain ⟨f,hf,hj,hi⟩ := S.separates (e.injective.ne hne)
    exact ⟨f,fun _ _ h => S.preserved hf _ h,hj,hi⟩)
    Finset.univ (fun i => (x i).val) (fun i => (x i).property) hx
  exact funext (fun i => Subtype.ext (hr i (Finset.mem_univ _)))

theorem space_le_range (a : S.pieces) : S.space a ≤ (S.add e).range := by
  obtain ⟨i,rfl⟩ := e.surjective a
  intro x hx
  let y : ∀ j, S.space (e j) := Pi.single i ⟨x,hx⟩
  refine ⟨y,?_⟩
  change ∑ j, (y j).val = x
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hji
    dsimp [y]
    rw [Pi.single_eq_of_ne hji]
    rfl)]
  dsimp [y]
  rw [Pi.single_eq_same]

theorem add_surjective (hi : Irreducible H.subtype) (a : S.pieces) :
    Function.Surjective (S.add e) := by
  have hg : ∀ g : H, ∀ x ∈ (S.add e).range, H.subtype g x ∈ (S.add e).range := by
    rintro g _ ⟨x,rfl⟩
    change g.val (∑ i, (x i).val) ∈ _
    rw [map_sum]
    exact (S.add e).range.sum_mem fun i _ => S.space_le_range e _
      (S.move g (e i) (x i).property)
  apply LinearMap.range_eq_top.mp
  rcases hi.invariant _ hg with he | he
  · have hle := S.space_le_range e a
    rw [he] at hle
    exact (Submodule.nontrivial_iff_ne_bot.mp (S.nontrivial a) (eq_bot_iff.mpr hle)).elim
  exact he

noncomputable def blocks (hi : Irreducible H.subtype) (a : S.pieces) : Blocks H t where
  space i := S.space (e i)
  nontrivial _ := S.nontrivial _
  sum := ⟨S.add_injective e,S.add_surjective e hi a⟩
  perm := e.symm.permCongrHom.toMonoidHom.comp S.perm
  move g i x := by
    change g.val x.val ∈ S.space (e (e.symm (S.perm g (e i))))
    rw [Equiv.apply_symm_apply]
    exact S.move g _ x.property

theorem unique [Finite V] (hp : Primitive H) : Subsingleton S.pieces := by
  let _ := S.finite.fintype
  constructor
  intro a b
  by_contra hne
  have ht : 2 ≤ Fintype.card S.pieces := Fintype.one_lt_card_iff.mpr ⟨a,b,hne⟩
  exact (hp.2 _ ht).false (S.blocks (Fintype.equivFin S.pieces).symm hp.1 a)

theorem injective [Finite V] (hp : Primitive H)
    {f : Module.End K V} (hf : f ∈ S.family) (hne : f ≠ 0) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  by_contra hx'
  obtain ⟨a,ha⟩ := S.exists_piece hx'
  have hfa := ha (show f ∈ S.ann x from ⟨hf,hx⟩)
  have hfull : S.space a = ⊤ := by
    rcases hp.1.invariant (S.space a) (by
      intro g y hy
      have hm := S.move g a hy
      rw [(S.unique hp).elim (S.perm g a) a] at hm
      exact hm) with he | he
    · exact (Submodule.nontrivial_iff_ne_bot.mp (S.nontrivial a) he).elim
    exact he
  exact hne (LinearMap.ext fun y => ((show y ∈ S.space a from hfull.symm ▸
    Submodule.mem_top) hfa).2)

end Operators
end GI.Linear
