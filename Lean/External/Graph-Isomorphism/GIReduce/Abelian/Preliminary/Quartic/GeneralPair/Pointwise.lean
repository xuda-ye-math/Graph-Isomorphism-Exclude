module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Clips
public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Layout

@[expose] public section

/-!
# Detection on one of the two copies of an original slot
-/

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Faithful Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (C : Cover.Chart H Q I n) (π : G →* Q)
    (e : π.ker ≃* (∀ i, K i)) (h : C.Valid q π e)
    (hw : listGroup C.roots = π.ker.comap q)
    [DecidableEq I] (L : C.Layout) (h0 : C.view.ρ.toPerm = H.subtype)
    (hl : L.Linked h)

local notation "D" => chart q C π hw
local notation "M" => layout q C π h.top hw L h0
local notation "V" => valid q C π e h hw

def firstRoot (x : (D).top.ker) : C.top.ker := ⟨first q π x.val,x.property⟩

def secondRoot (x : (D).top.ker) : C.top.ker :=
  ⟨second q π x.val, (same q C π h.top x.val).symm.trans
    (show C.top (first q π x.val) = 1 from x.property)⟩

include h in
omit [DecidableEq I] in
theorem lift_top (x : (D).top.ker) : Double.top π (denote q π x.val) = 1 := by
  change x.val ∈ ((Double.top π).comp (denote q π)).ker
  rw [← (valid q C π e h hw).top]
  exact x.property

include hl in
theorem pointwise (i : I ⊕ I) (x : (D).top.ker)
    (hx : ∀ y, (M).owner y = some i → (D).view.ρ.toPerm x.val y = y) :
    (V).entry i x = 1 := by
  rw [action] at hx
  cases i with
  | inl i =>
    change h.entry i (firstRoot q C π hw x) = 1
    apply hl.pointwise
    intro p hp
    rw [h0]
    have hh := hx (finSumFinEquiv (Sum.inl p)) ((owner_left C L p).trans
      (congrArg (Option.map Sum.inl) hp))
    change x.val.val _ = _ at hh
    rw [act_left] at hh
    exact Sum.inl.inj (finSumFinEquiv.injective hh)
  | inr i =>
    change h.entry i (secondRoot q C π e h hw x) = 1
    apply hl.pointwise
    intro p hp
    rw [h0]
    have hh := hx (finSumFinEquiv (Sum.inr p)) ((owner_right C L p).trans
      (congrArg (Option.map Sum.inr) hp))
    change x.val.val _ = _ at hh
    rw [act_right] at hh
    exact Sum.inr.inj (finSumFinEquiv.injective hh)

end GI.Abelian.Preliminary.GeneralPair
