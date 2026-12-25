module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Linked
public import GIReduce.Abelian.Preliminary.Quartic.Paired.Growth

@[expose] public section

/-!
# An exact ordinary chart for the center test

Each original row contributes one paired factor. The equality
subgroup contains the diagonal relations, and the two copies share
one top action and the same row permutation.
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

theorem row_nontrivial (i : I) (hi : Nontrivial (K i)) : Nontrivial (row E i) := by
  obtain ⟨a,ha⟩ := exists_ne (1 : K i)
  let u : row E i := ⟨(a,a),rfl⟩
  exact ⟨u,1,fun h => ha (congrArg (fun x : row E i => x.val.1) h)⟩

variable [(product π e E).Normal] (N : List H) (hN : listGroup N = (product π e E).comap q)
    [DecidableEq I] (L : C.Layout) (h0 : C.view.ρ.toPerm = H.subtype) (ht : t ≤ n)
    (hl : L.Linked h) (rows : ∀ i, Nontrivial (K i))

include ht hl rows in
theorem geometry :
    (cut q C π e E h W hw N hN).Geometry
      (layout q Zs C W hw L h0 (same_top q Zs C π h.top (product_le _ _ _))) where
  action := chart_action q Zs C W hw
  degree := ht.trans (Nat.le_add_right _ _)
  linked := linked q C π e E h W hw L h0 (same_top q Zs C π h.top (product_le _ _ _)) hl
  rows := fun i => row_nontrivial E i (rows i)

end GI.Abelian.Preliminary.Paired
