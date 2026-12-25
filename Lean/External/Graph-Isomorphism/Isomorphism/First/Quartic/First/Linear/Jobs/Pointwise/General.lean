module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Empty
public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Pointwise

@[expose] public section

/-!
# Independent slot labels on the first paired attachment test

The two halves embed the original row labels into disjoint summands.
A mask restricted to one half is either a singleton or empty. Both
cases are verified on the underlying permutation before using the
quotient map.
-/

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Faithful Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (C : Cover.Chart H Q I n) (π : G →* Q)
    (e : π.ker ≃* (∀ i, K i)) (h : C.Valid q π e)
    (hw : listGroup C.roots = π.ker.comap q)
    [DecidableEq I] (L : C.Layout) (h0 : C.view.ρ.toPerm = H.subtype)

include h0 in
theorem half (mask : L.Masked) (empty : C.EmptyClip) (σ : I → I ⊕ I)
    (hσ : Function.Injective σ) (j : I ⊕ I) (x : C.top.ker) (p : Fin n) :
    (C.clip (Direct.singleton j ∘ σ) x.val).val p =
      if (L.owner p).map σ = some j then x.val.val p else p := by
  by_cases h : ∃ i, σ i = j
  · obtain ⟨i,rfl⟩ := h
    have he : Direct.singleton (σ i) ∘ σ = Direct.singleton i := by
      funext r
      simp [Direct.singleton,hσ.eq_iff]
    have hs : (L.owner p).map σ = some (σ i) ↔ L.owner p = some i := by
      cases L.owner p <;> simp [hσ.eq_iff]
    rw [he,if_congr hs rfl rfl]
    have hx := mask.row i x p
    rw [h0] at hx
    exact hx
  · have ne : ∀ i, σ i ≠ j := fun i hi => h ⟨i,hi⟩
    have he : Direct.singleton j ∘ σ = fun _ => false := by
      funext r
      simp [Direct.singleton,ne]
    have hs : (L.owner p).map σ ≠ some j := by
      cases L.owner p <;> simp [ne]
    rw [he,empty x,ite_eq_right hs]
    rfl

theorem masked (mask : L.Masked) (empty : C.EmptyClip) :
    (layout q C π h.top hw L h0).Masked := by
  constructor
  · intro x y hy
    rw [action]
    change x.val.val y = y
    change owner C L y = none at hy
    obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective y
    cases p with
    | inl p =>
      rw [owner_left] at hy
      have he := mask.top (firstRoot q C π hw x) p (by simpa using hy)
      rw [h0] at he
      rw [act_left]
      exact congrArg (fun a : Fin n => finSumFinEquiv (Sum.inl a)) he
    | inr p =>
      rw [owner_right] at hy
      have he := mask.top (secondRoot q C π e h hw x) p (by simpa using hy)
      rw [h0] at he
      rw [act_right]
      exact congrArg (fun a : Fin n => finSumFinEquiv (Sum.inr a)) he
  · intro j x y
    let b := Direct.singleton j
    have hr : Paired.visible q π.ker (clip q C π hw b x.val) =
        (C.clip (b ∘ Sum.inl) (first q π x.val),C.clip (b ∘ Sum.inr) (second q π x.val)) := by
      rw [Paired.visible_eq]
      exact Paired.read_enter q π.ker C C.roots hw _
        (clip_mem q C π e h b x.val (lift_top q C π e h hw x))
    rw [action]
    change (clip q C π hw b x.val).val y =
      if owner C L y = some j then x.val.val y else y
    obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective y
    cases p with
    | inl p =>
      have hf : first q π (clip q C π hw b x.val) =
          C.clip (b ∘ Sum.inl) (first q π x.val) := congrArg Prod.fst hr
      have he := half C L h0 mask empty Sum.inl Sum.inl_injective j (firstRoot q C π hw x) p
      change (C.clip (b ∘ Sum.inl) (first q π x.val)).val p =
        if (L.owner p).map Sum.inl = some j then (first q π x.val).val p else p at he
      rw [act_left,owner_left,act_left,hf,he]
      split <;> rfl
    | inr p =>
      have hf : second q π (clip q C π hw b x.val) =
          C.clip (b ∘ Sum.inr) (second q π x.val) := congrArg Prod.snd hr
      have he := half C L h0 mask empty Sum.inr Sum.inr_injective j
        (secondRoot q C π e h hw x) p
      change (C.clip (b ∘ Sum.inr) (second q π x.val)).val p =
        if (L.owner p).map Sum.inr = some j then (second q π x.val).val p else p at he
      rw [act_right,owner_right,act_right,hf,he]
      split <;> rfl

end GI.Abelian.Preliminary.GeneralPair
