module

public import GIReduce.Bound.LogSquared.OneSided.Packet

@[expose] public section

/-!
# A request test on the genuine row bound and the left operand
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
structure Eligible (d : ℕ) (μ : G →* L) (q : Question k G) : Prop where
  size : q.problem.q ≤ d
  full : (Wreath.map (Fin q.problem.q) (μ.comp (MonoidHom.fst G q.extra.group))).ker ≤
    listGroup q.problem.left.generators

variable {C : Base d (width d w) μ} (hr : Room F c w C N (width d w))
    (hu : Gate.Cap j N u) (R : Numbered k s G) (fee : ℕ)
    (q : Question k G) (f : Inputs F c w u)

/-- Check the width on every trace. The kernel inclusion is used
only for correctness and is never tested by the machine. -/
def send : Dialogue F c w u q.Reply :=
  .charge fee (if hq : q.problem.q ≤ d then
    let h := hr.pull (MonoidHom.fst G q.extra.group)
    .ask (packet h hu q.problem hq) fun a =>
      .done (decode h hu q.problem hq (addAuxiliary R q.extra) a)
  else .done none)

theorem send_exact (hq : Eligible d μ q) (ok : Checks f (send hr hu R fee q)) :
    q.Good s ((send hr hu R fee q).run f) := by
  rw [send,dite_eq_left hq.size] at ok ⊢
  exact good (hr.pull (MonoidHom.fst G q.extra.group)) hu q.problem hq.size
    (addAuxiliary R q.extra) _ hq.full (ok _ List.mem_cons_self)

theorem send_cost :
    (send hr hu R fee q).localCost f = fee ∧ ((send hr hu R fee q).requests f).length ≤ 1 := by
  unfold send
  split
  · exact ⟨Nat.add_zero _,le_rfl⟩
  exact ⟨Nat.add_zero _,Nat.zero_le _⟩

end GI.LogSquared.Wide.OneSided
end
