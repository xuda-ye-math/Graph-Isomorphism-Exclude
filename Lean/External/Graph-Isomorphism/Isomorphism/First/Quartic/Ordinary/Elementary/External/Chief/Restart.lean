module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Advance
public import GIReduce.Vector.Affine.Quartic.Restart
public import GIMachine.Quartic.Affine.Principal.Restriction

@[expose] public section

/-!
# Replaying successive interruptions on the composite child
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

/-- A successful search fixes the current record. Otherwise the new
projection is composed with the projection recorded from the root. -/
def restart (C : N.Restriction) : N.Restriction :=
  match (search C.child C.simple C.positive).answer.getLeft? with
  | none => C
  | some A => C.comp A.toRestriction

theorem restart_iteration (k : ℕ) (C : N.Restriction) (h : C.child.action.weight ≤ k) :
    restart^[k] C = C.comp (restartSearch k C.child C.simple C.positive h).last := by
  induction k generalizing C with
  | zero =>
    exact ((C.child.action.weight_pos (C.child.commutant_field C.simple C.positive)).not_ge h).elim
  | succ k ih =>
    rw [restartSearch]
    dsimp only
    split
    · rename_i D hd
      have fix : restart C = C := by rw [restart,hd]; rfl
      exact Function.iterate_fixed fix _
    · rename_i A ha
      have step : restart C = C.comp A.toRestriction := by rw [restart,ha]; rfl
      rw [Function.iterate_succ_apply,step]
      have hA : A.child.action.weight ≤ k := Nat.le_of_lt_succ
        ((A.weight_lt A.strict).trans_le h)
      have e := ih (C.comp A.toRestriction) hA
      rw [e]
      rfl

variable (hs : N.action.Simple) (hn : 0 < N.dimension)

theorem iterates :
    restart^[N.dimension] (Restriction.refl N hs hn) = (descend N hs hn).last :=
  restart_iteration _ _ (by
    change N.action.weight ≤ N.dimension
    rw [N.dimension_eq]
    exact N.action.weight_le)

theorem final_search (k : ℕ) (h : N.action.weight ≤ k) :
    let D := restartSearch k N hs hn h
    (search D.last.child D.last.simple D.last.positive).answer = .inr D.series := by
  induction k generalizing N with
  | zero => exact ((N.action.weight_pos (N.commutant_field hs hn)).not_ge h).elim
  | succ k ih =>
    rw [restartSearch]
    dsimp only
    split
    · rename_i C hc
      exact hc
    · rename_i A _
      exact ih A.simple A.positive (Nat.le_of_lt_succ ((A.weight_lt A.strict).trans_le h))

theorem last_search :
    let D := descend N hs hn
    (search D.last.child D.last.simple D.last.positive).answer = .inr D.series :=
  final_search hs hn N.dimension (by rw [N.dimension_eq]; exact N.action.weight_le)

end GI.Vector.Affine.Frame.Chief
