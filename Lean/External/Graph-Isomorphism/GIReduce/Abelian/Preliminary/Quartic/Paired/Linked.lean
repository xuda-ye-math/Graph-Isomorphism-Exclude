module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Pointwise

@[expose] public section

/-!
# Equivariance of the jointly clipped slots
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
omit [DecidableEq I] in
theorem denote_clip (b : I → Bool) (x : (D).top.ker) :
    (denote q Zs ((D).clip b x.val)).val =
      (q (C.clip b (fst q Zs x.val)),q (C.clip b (snd q Zs x.val))) :=
  congrArg (q.prodMap q)
    (read_clip q C π e E h W hw b x.val (lift_top q C π e E h W hw x))

include hl in
theorem conjugate (g : carrier q Zs) (x : (D).top.ker) (i j : I)
    (hs : (M).slots g (some i) = some j) :
    denote q Zs ((D).clip (Direct.singleton j) (MulAut.conjNormal g x).val) =
      denote q Zs g * denote q Zs ((D).clip (Direct.singleton i) x.val) * (denote q Zs g)⁻¹ := by
  have h₁ : L.slots (fst q Zs g) (some i) = some j := hs
  have h₂ : L.slots (snd q Zs g) (some i) = some j := by
    rw [← slots_eq q Zs C L htop g]
    exact h₁
  let u := firstRoot q C π e E W hw x
  let v := secondRoot q C π e E W hw htop x
  have eu : fst q Zs (MulAut.conjNormal g x).val =
      (MulAut.conjNormal (fst q Zs g) u).val := by
    rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv,MulAut.conjNormal_apply]
    rfl
  have ev : snd q Zs (MulAut.conjNormal g x).val =
      (MulAut.conjNormal (snd q Zs g) v).val := by
    rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv,MulAut.conjNormal_apply]
    rfl
  apply Subtype.ext
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
    denote_clip q C π e E h W hw,denote_clip q C π e E h W hw,eu,ev]
  exact Prod.ext (hl.conjugate _ u _ _ h₁) (hl.conjugate _ v _ _ h₂)

include hl in
theorem linked : (M).Linked V where
  pointwise := pointwise q C π e E h W hw L h0 htop hl
  conjugate := conjugate q C π e E h W hw L h0 htop hl

end GI.Abelian.Preliminary.Paired
