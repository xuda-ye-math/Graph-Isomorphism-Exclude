module

public import GIReduce.LogSquared.Coordinates.WholeIndex

@[expose] public section

/-!
# Testing a local restriction using the table of one orbit representative
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open GI.Simple
variable
    (O : SlotOrbit C.activePerm)


def sameAction (u v : groupAt C i) : Bool :=
  let _ := C.factorEq i
  (table C i).rows.all fun t => decide (u.val t = v.val t)

theorem sameAction_iff (u v : groupAt C i) : sameAction C i u v = true ↔ u = v := by
  let _ := C.factorEq i
  unfold sameAction
  rw [List.all_eq_true]
  constructor
  · intro h
    exact Subtype.ext (MulEquiv.ext fun t => of_decide_eq_true (h t ((table C i).all t)))
  rintro rfl t _
  exact decide_eq_true rfl

def localCheck (u : groupAt C i) : Bool :=
  match outcome C (O.embed (O.kind i)) with
  | none => sameAction C i 1 u
  | some _ => (table C i).rows.any fun t =>
      sameAction C i (toInner (MonoidHom.id _) (C.movingAut_full i) t) u

theorem localCheck_iff (u : groupAt C i) :
    localCheck C i O u = true ↔ u ∈ restriction C i O := by
  unfold localCheck restriction
  cases outcome C (O.embed (O.kind i)) with
  | none =>
    exact (sameAction_iff C i 1 u).trans (eq_comm.trans Subgroup.mem_bot.symm)
  | some a =>
    rw [List.any_eq_true]
    constructor
    · rintro ⟨t,_,ht⟩
      exact ⟨t,(sameAction_iff C i _ _).mp ht⟩
    rintro ⟨t,ht⟩
    exact ⟨t,(table C i).all t,(sameAction_iff C i _ _).mpr ht⟩

variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
variable {B : Type} [Group B] (f : B →* N.G) [Fintype (Whole C c main O)]

def allChecks (g : B) : Bool :=
  decide (∀ x : Whole C c main O,
    localCheck C (O.embed (localKind C c main O x)) O
      (((wholeMotion C c main O).restrict f).step _ g x rfl) = true)

theorem allChecks_iff (g : B) :
    allChecks C O c main f g = true ↔ g ∈ allowed C c main O f := by
  rw [allChecks,decide_eq_true_eq]
  constructor
  · rintro h j x rfl
    exact (localCheck_iff _ _ _ _).mp (h x)
  intro h x
  exact (localCheck_iff _ _ _ _).mpr (h _ x rfl)

end Native
end

end GI.LogSquared.Coordinates

