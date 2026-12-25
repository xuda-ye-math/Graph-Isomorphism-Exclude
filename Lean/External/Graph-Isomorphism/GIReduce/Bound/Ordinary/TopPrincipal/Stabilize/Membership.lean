module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Image

@[expose] public section

/-!
# Computing membership in the mixed subgroup on the original domain

The supplied list of subgroup generators gives both a compressed
presentation and a membership test. Neither an oracle for the
subgroup nor a list of all its elements is used.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

open GI.FiniteAlgebra GI.Position.Batches.Mixed

variable {p d t : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {A : C.Action i F V} {K : Subgroup (C.labels.stabilizer i)}
    {Y : Layout G X ι} (D : A.Formal K Y t)

def compress : A.Formal K Y t :=
  let R := (N.domain.restrict (C.labels.stabilizer i)).restrict K
  {D with
    gens := R.reduce D.gens
    generated := (R.reduce_eq _).trans D.generated}

theorem short : D.compress.gens.length ≤ Fintype.card P ^ 2 :=
  ((N.domain.restrict (C.labels.stabilizer i)).restrict K).reduce_bound _

def member :=
  (N.domain.restrict (C.labels.stabilizer i)).member (D.gens.map K.subtype)

theorem member_iff (g : C.labels.stabilizer i) : D.member g = true ↔ g ∈ K := by
  rw [member,Service.Domain.member_iff,listGroup_map,D.generated,
    Subgroup.map_top,Subgroup.range_subtype]

theorem kernel_bound [DecidableEq G] [Finite G] (v w : V) (g : C.labels.stabilizer i) :
    let u := N.numbered.toPerm.comp ((C.labels.stabilizer i).subtype.comp K.subtype)
    let hu : Function.Injective u := N.numberedDomain.faithful.comp
      ((C.labels.stabilizer i).subtype_injective.comp K.subtype_injective)
    let m := Fintype.card P
    let l := Fintype.card X * 2^t
    ((D.compress.node v w g).lifts u hu D.compress.φ D.compress.gens).kernel.length ≤
      m^2 + (l+m)*(m+l) := by
  let := D.pointType
  intro u hu m l
  have he : Fintype.card Y.Point ≤ l := (Nat.card_eq_fintype_card.symm.le.trans D.pointBound)
  apply ((D.compress.node v w g).kernel_size u hu D.compress.φ D.compress.gens).trans
  exact Nat.add_le_add D.short (Nat.mul_le_mul (Nat.add_le_add_right he m)
    (Nat.add_le_add_left he m))

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal
