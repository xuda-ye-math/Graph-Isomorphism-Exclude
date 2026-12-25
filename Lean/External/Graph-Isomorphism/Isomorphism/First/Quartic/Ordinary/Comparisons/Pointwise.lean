module

public import GIReduce.Bound.Ordinary.Enlarge.Ticket
public import GIReduce.Bound.Height.Joined.Ticket
public import GIReduce.Bound.Height.Meeting.Frame
public import Isomorphism.First.Alternative.Register.Frame

@[expose] public section

/-!
# Pointwise lifts for restoration frames

Restoring a row enlarges the permutation domain by the top action.
The kernel fixes the added points. On the original points the lift
agrees with the input exactly on the selected row. This gives the
same table invariant for both kinds of restoration, regardless of
the projected coset and, in the late case, the supported kernel.
-/

namespace GI.Faithful.Linked.Presented

open GI.RAM.FrameTable

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    (x : Presented d m s k n G Q)

theorem lifted_clips (a : x.Slots) (g : x.readTop.ker) :
    Clips x.owner (x.numbering a) g.val.val (x.lifted a g).val.val := by
  intro y
  obtain ⟨r,rfl⟩ := (finSumFinEquiv (m := s) (n := n)).surjective y
  rw [x.action_eval,x.action_eval]
  cases r with
  | inl y =>
    have e (h : x.readTop.ker) : x.topAction h.val = 1 := x.top_ker.ge h.property
    rw [Sum.map_inl,Sum.map_inl,e,e]
    split <;> rfl
  | inr y =>
    rw [Sum.map_inr,Sum.map_inr,x.owner_point]
    change finSumFinEquiv (.inr (x.P.value (x.unpack (x.lifted a g)).val y)) =
      if x.numbering (.inl (x.position y)) = x.numbering a then
        finSumFinEquiv (.inr (x.P.value (x.unpack g).val y)) else finSumFinEquiv (.inr y)
    rw [x.lifted_eval]
    cases a with
    | inl i =>
      change finSumFinEquiv (.inr (x.P.value (x.P.patch i.val (x.unpack g)).val y)) = _
      split <;> rename_i h
      · have e : x.position y = i := Sum.inl.inj (x.numbering.injective h)
        rw [x.P.patch_inside i.val (x.unpack g) (x := y) (congrArg Subtype.val e)]
      · have e : x.position y ≠ i := fun e => h (congrArg (x.numbering ∘ Sum.inl) e)
        rw [x.P.patch_outside i.val (x.unpack g) (x := y) (fun he => e (Subtype.ext he))]
    | inr i =>
      change finSumFinEquiv (.inr (x.P.value 1 y)) = _
      rw [map_one]
      split
      · rename_i h
        cases x.numbering.injective h
      rfl

theorem numbered_clips (a : Fin (x.active.card+1)) (g : x.readTop.ker) :
    Clips x.owner a g.val.val (x.lifted (x.numbering.symm a) g).val.val := by
  simpa only [Equiv.apply_symm_apply] using x.lifted_clips (x.numbering.symm a) g

variable {x} {A B : x.Side}

theorem Side.Ticket.pointwise (q : A.Ticket B) : Pointwise q.frame := by
  cases q with
  | first z => exact A.E.numbered_clips
  | second z => exact B.E.numbered_clips

theorem Side.Join.Ticket.pointwise [Finite G] {Φ : ℝ} {J : A.Join B Φ} (q : J.Ticket) :
    Pointwise q.frame := by
  cases q with
  | first z => exact A.presented.numbered_clips
  | second z => exact B.presented.numbered_clips

theorem Cuts.pointwise [Finite G] [DecidableEq G] (T : x.Cuts) (a b : GeneratorCoset G) :
    Pointwise (T.frame a b) :=
  x.numbered_clips

end GI.Faithful.Linked.Presented
