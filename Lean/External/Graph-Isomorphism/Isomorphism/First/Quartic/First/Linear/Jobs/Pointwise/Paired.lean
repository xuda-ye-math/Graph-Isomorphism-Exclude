module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Layout
public import GIReduce.Abelian.Preliminary.Quartic.Paired.Pointwise

@[expose] public section

/-!
# Clipping the paired chart used for center tests

Both copies use the original owner. The synchronized pair has equal
top images, so both projections of a top-kernel element lie in the
original top kernel. The paired read after clipping recovers exactly
the two clipped projections, even when the denominator is nontrivial.
-/

namespace GI.Abelian.Preliminary.Paired

open GI.Faithful Centers Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (C : Cover.Chart H Q I n) (π : G →* Q)
    (e : π.ker ≃* (∀ i, K i)) (E : ∀ i, Subgroup (K i))
    [∀ i, (E i).Normal] [(product π e (Direct.centers E)).Normal]
    (h : C.Valid q π e)

local notation "Zs" => product π e (Direct.centers E)

variable (W : List H) (hw : listGroup W = (product π e (Direct.centers E)).comap q)
    [DecidableEq I] (L : C.Layout) (h0 : C.view.ρ.toPerm = H.subtype)
    (htop : ∀ x ∈ pairs q (product π e (Direct.centers E)), C.top x.1 = C.top x.2)

include h in
theorem masked (mask : L.Masked) : (layout q Zs C W hw L h0 htop).Masked := by
  constructor
  · intro x y hy
    rw [chart_action]
    change x.val.val y = y
    obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective y
    cases p with
    | inl p =>
      have he := mask.top (firstRoot q C π e E W hw x) p ((owner_left C L p).symm.trans hy)
      rw [h0] at he
      rw [act_left]
      exact congrArg (fun a : Fin n => finSumFinEquiv (Sum.inl a)) he
    | inr p =>
      have he := mask.top (secondRoot q C π e E W hw htop x) p ((owner_right C L p).symm.trans hy)
      rw [h0] at he
      rw [act_right]
      exact congrArg (fun a : Fin n => finSumFinEquiv (Sum.inr a)) he
  · intro i x y
    let b := Direct.singleton i
    have hr := read_clip q C π e E h W hw b x.val (lift_top q C π e E h W hw x)
    rw [chart_action]
    change (clip q Zs C W hw b x.val).val y =
      if owner C L y = some i then x.val.val y else y
    obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective y
    cases p with
    | inl p =>
      have hf : fst q Zs (clip q Zs C W hw b x.val) = C.clip b (fst q Zs x.val) :=
        congrArg Prod.fst hr
      have he := mask.row i (firstRoot q C π e E W hw x) p
      rw [h0] at he
      change (C.clip b (fst q Zs x.val)).val p =
        if L.owner p = some i then (fst q Zs x.val).val p else p at he
      rw [act_left,owner_left,act_left,hf,he]
      split <;> rfl
    | inr p =>
      have hf : snd q Zs (clip q Zs C W hw b x.val) = C.clip b (snd q Zs x.val) :=
        congrArg Prod.snd hr
      have he := mask.row i (secondRoot q C π e E W hw htop x) p
      rw [h0] at he
      change (C.clip b (snd q Zs x.val)).val p =
        if L.owner p = some i then (snd q Zs x.val).val p else p at he
      rw [act_right,owner_right,act_right,hf,he]
      split <;> rfl

end GI.Abelian.Preliminary.Paired
