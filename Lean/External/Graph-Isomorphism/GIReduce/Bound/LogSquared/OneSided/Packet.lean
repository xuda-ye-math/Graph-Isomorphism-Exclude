module

public import GIReduce.Bound.LogSquared.OneSided.Recover

@[expose] public section

/-!
# A limited request with the diagonal operand sent first
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
variable {C : Base d (width d w) μ} (hr : Room F c w C N (width d w))
    (hu : Gate.Cap j N u) (q : WreathRequest k G) (hq : q.q ≤ d)

include hq in
theorem symmetric : GammaHat d (⊤ : Subgroup (Equiv.Perm (Fin q.q))) :=
  (GammaHat.perm (by simpa using hq)).subgroup _

def packet : Limited F c w u :=
  let hl := hq.trans (width_lower d w)
  ⟨hr.submit q.right q.left q.positive hl (symmetric q hq) (SplitFrame.all q _) (SplitFrame.all q _),
    fun hj => (Nat.add_le_add_left
      (hr.grade q.right q.left q.positive hl (symmetric q hq) (SplitFrame.all q _) (SplitFrame.all q _)) _).trans
        (hu hj)⟩

variable (R : Numbered k s G) (y : reply (packet hr hu q hq))

def decode : q.Reply :=
  shrink (q.group R) (recover C q.right q.left q.positive (hq.trans (width_lower d w)) R
    (Room.limitReply (packet hr hu q hq).val.val y))

theorem compact : Compact (q.q+q.q*s) (decode hr hu q hq R y) := shrink_compact _ _

theorem good (hl : (Wreath.map (Fin q.q) μ).ker ≤ listGroup q.left.generators)
    (hy : valid (packet hr hu q hq) y) : q.Good (s := s) (decode hr hu q hq R y) := by
  refine ⟨?_,compact hr hu q hq R y⟩
  unfold decode
  rw [Room.limitReply_eq _ _ hy,shrink_exact]
  exact exact_recovery C q.right q.left q.positive (hq.trans (width_lower d w)) R y hl hy.1

end GI.LogSquared.Wide.OneSided
end
