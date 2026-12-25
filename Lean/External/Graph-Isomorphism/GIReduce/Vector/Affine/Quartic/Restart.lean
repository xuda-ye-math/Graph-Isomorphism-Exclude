module

public import GIReduce.Vector.Affine.Quartic.Scan

@[expose] public section

/-!
# Restarting chief search after a strict restriction

Every failure starts a new search at the trivial subgroup of the smaller
frame. Compose the embeddings and quotient maps as the search unwinds.
The composite index bounds the number of restarts and the eventual grid
size. The counters include work done before every interruption.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

structure Descent (N : Frame.{0,0} p P d) where
  last : N.Restriction
  series : last.child.Chief
  restarts : ℕ
  rounds : ℕ
  steps : ℕ
  refinements : ℕ
  inspections : ℕ
  doubling : 2 ^ restarts ≤ last.embed.range.index
  length : rounds ≤ (restarts + 1) * Fintype.card P ^ 2
  work : steps ≤ rounds * (Fintype.card P ^ 2 + 1)
  cuts : refinements ≤ rounds * Fintype.card P ^ 2
  checks : inspections = rounds + (restarts + 1)
  completed : series.n ≤ rounds

namespace Descent

variable (L : Ledger N (Chief.n (N := N)) (Fintype.card P ^ 2))

def finish (C : N.Chief) (hc : L.answer = .inr C) : Descent N where
  last := Restriction.refl N C.simple C.positive
  series := C
  restarts := 0
  rounds := L.rounds
  steps := L.steps
  refinements := L.refinements
  inspections := L.inspections
  doubling := by
    change 2 ^ 0 ≤ (MonoidHom.id N.G).range.index
    rw [Subgroup.index_eq_one.mpr (MonoidHom.range_eq_top.mpr Function.surjective_id)]
    exact le_rfl
  length := by rw [zero_add,one_mul]; exact L.length
  work := L.work
  cuts := L.cuts
  checks := L.checks
  completed := (L.success C hc).le

def restart (C : N.StrictRestriction) (D : Descent C.child) : Descent N where
  last := C.comp D.last
  series := D.series
  restarts := D.restarts + 1
  rounds := D.rounds + L.rounds
  steps := D.steps + L.steps
  refinements := D.refinements + L.refinements
  inspections := D.inspections + L.inspections
  doubling := by
    change 2 ^ (D.restarts + 1) ≤ (C.embed.comp D.last.embed).range.index
    rw [pow_succ,MonoidHom.range_comp,Subgroup.index_map_of_injective _ C.faithful]
    exact Nat.mul_le_mul D.doubling C.strict
  length := by rw [Nat.succ_mul]; exact Nat.add_le_add D.length L.length
  work := by rw [Nat.add_mul]; exact Nat.add_le_add D.work L.work
  cuts := by rw [Nat.add_mul]; exact Nat.add_le_add D.cuts L.cuts
  checks := by rw [D.checks,L.checks]; omega
  completed := D.completed.trans (Nat.le_add_right _ _)

variable (D : Descent N)

theorem depth : D.restarts ≤ Nat.log 2 N.dimension :=
  Nat.le_log_of_pow_le (by decide) (D.doubling.trans D.last.index_le)

theorem scans : D.restarts + 1 ≤ N.dimension :=
  (Nat.lt_two_pow_self).trans_le (D.doubling.trans D.last.index_le)

theorem series_length : D.series.n ≤ Fintype.card P ^ 2 := by
  have h : 2 ^ D.series.n ≤ Nat.card D.last.child.G := by
    have aux : ∀ i : Fin (D.series.n + 1), 2 ^ i.val ≤ Nat.card (D.series.level i).group := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.card_pos
      | succ i ih =>
        rw [Fin.val_succ,pow_succ']
        exact (Nat.mul_le_mul_left _ ih).trans (subgroup_doubles (D.series.step i).strict)
    exact (aux (Fin.last _)).trans (Subgroup.card_le_card_group _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans (card_bound _))

end Descent

variable [DecidableEq P]

def restartSearch (k : ℕ) (N : Frame.{0,0} p P d) (hs : N.action.Simple)
    (hn : 0 < N.dimension) (hw : N.action.weight ≤ k) : Descent N := by
  cases k with
  | zero => exact False.elim ((N.action.weight_pos (N.commutant_field hs hn)).not_ge hw)
  | succ k =>
    let L := search N hs hn
    match he : L.answer with
    | .inr C => exact Descent.finish L C he
    | .inl C =>
      let D := restartSearch k C.child C.simple C.positive
        (Nat.le_of_lt_succ ((C.weight_lt C.strict).trans_le hw))
      exact Descent.restart L C D

def descend (N : Frame.{0,0} p P d) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    Descent N :=
  restartSearch N.dimension N hs hn (by rw [N.dimension_eq]; exact N.action.weight_le)

end GI.Vector.Affine.Frame.Chief
