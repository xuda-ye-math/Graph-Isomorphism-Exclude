module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Clips
public import GIReduce.Abelian.Preliminary.Quartic.Paired.Layout

@[expose] public section

/-!
# Pointwise detection on the union of two corresponding slots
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
local notation "Y" => pairs (MonoidHom.id G) Zs

variable (W : List H) (hw : listGroup W = (product π e (Direct.centers E)).comap q)

variable [DecidableEq I] (L : C.Layout) (h0 : C.view.ρ.toPerm = H.subtype)
    (htop : ∀ x ∈ pairs q (product π e (Direct.centers E)), C.top x.1 = C.top x.2)
    (hl : L.Linked h)

local notation "D" => chart q Zs C W hw
local notation "M" => layout q Zs C W hw L h0 htop
local notation "V" => valid q C π e E h W hw

include h in
omit [DecidableEq I] [∀ i,(E i).Normal] in
theorem lift_top (x : (D).top.ker) :
    top π Zs (denote q Zs x.val) = 1 := by
  change x.val ∈ ((top π Zs).comp (denote q Zs)).ker
  rw [← chart_top q Zs C W hw π h.top]
  exact x.property

noncomputable def firstRoot (x : (D).top.ker) : C.top.ker := ⟨fst q Zs x.val,x.property⟩

noncomputable def secondRoot (x : (D).top.ker) : C.top.ker :=
  ⟨snd q Zs x.val, (htop _ (read_mem q Zs x.val)).symm.trans
      (show C.top (fst q Zs x.val) = 1 from x.property)⟩

omit [DecidableEq I] in
theorem entries (x : (D).top.ker) (i : I) :
    ((V).entry i x).val =
      (h.entry i (firstRoot q C π e E W hw x),h.entry i (secondRoot q C π e E W hw htop x)) :=
  rfl

include hl in
theorem pointwise (i : I) (x : (D).top.ker)
    (hx : ∀ y, (M).owner y = some i → (D).view.ρ.toPerm x.val y = y) :
    (V).entry i x = 1 := by
  rw [chart_action] at hx
  apply Subtype.ext
  rw [entries q C π e E h W hw htop]
  apply Prod.ext
  · apply hl.pointwise
    intro p hp
    rw [h0]
    have hh := hx (finSumFinEquiv (Sum.inl p)) ((owner_left C L p).trans hp)
    change x.val.val _ = _ at hh
    rw [act_left] at hh
    exact Sum.inl.inj (finSumFinEquiv.injective hh)
  · apply hl.pointwise
    intro p hp
    rw [h0]
    have hh := hx (finSumFinEquiv (Sum.inr p)) ((owner_right C L p).trans hp)
    change x.val.val _ = _ at hh
    rw [act_right] at hh
    exact Sum.inr.inj (finSumFinEquiv.injective hh)

end GI.Abelian.Preliminary.Paired
