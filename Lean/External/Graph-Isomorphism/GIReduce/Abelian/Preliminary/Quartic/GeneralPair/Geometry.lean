module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Linked
public import GIReduce.Abelian.Preliminary.Quartic.Paired.Growth

@[expose] public section

/-!
# Geometry for the doubled ordinary residual task

Each of the original rows gives two independent rows. Neither the
geometry nor its width requires a hypothesis on the two input cosets.
-/

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Faithful Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (C : Cover.Chart H Q I n) (π : G →* Q)
    (e : π.ker ≃* (∀ i, K i)) (E : ∀ i, Subgroup (K i)) (h : C.Valid q π e)
    (hw : listGroup C.roots = π.ker.comap q)
    [(product π e E).Normal] (N : List H) (hN : listGroup N = (product π e E).comap q)
    [DecidableEq I] (L : C.Layout) (h0 : C.view.ρ.toPerm = H.subtype) (ht : t ≤ n)
    (hl : L.Linked h) (rows : ∀ i, Nontrivial (K i))

include ht hl rows in
theorem geometry :
    (cut q C π e E h hw N hN).Geometry (layout q C π h.top hw L h0) where
  action := action q C π hw
  degree := ht.trans (Nat.le_add_right _ _)
  linked := linked q C π e h hw L h0 hl
  rows := fun i => rows (Double.idx i)

end GI.Abelian.Preliminary.GeneralPair
