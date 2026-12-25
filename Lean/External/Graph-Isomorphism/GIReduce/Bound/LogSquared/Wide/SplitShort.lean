module

public import GIReduce.Bound.LogSquared.Wide.SplitTable

@[expose] public section

/-!
# Direct use of a short wreath over a split group

For at most d rows, the entire symmetric group is allowed. This
avoids enumerating even the image of the action.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Tables GI.Faithful.Ordinary.Table.Local
namespace SplitFrame
variable {G : Type} [Group G] {s t n : ℕ} {R : Numbered d s G} (S : Split R)

variable {S} (h : Fits S F c w u N t)

variable (z : WreathRequest d G) (hz : z.q ≤ t)

theorem symmetric : GammaHat d (⊤ : Subgroup (Equiv.Perm (Fin z.q))) :=
  (GammaHat.perm (by simpa using z.short)).subgroup _

theorem all (x : GeneratorCoset z.Source) :
    Star.Inside (⊤ : Subgroup (Equiv.Perm (Fin z.q))) x :=
  ⟨fun _ _ => Subgroup.mem_top _,Subgroup.mem_top _⟩

def packet : Limited F c w u :=
  ⟨(room h).submit z.left z.right z.positive hz (symmetric z) (all z _) (all z _),
    fun hj => (Nat.add_le_add_left
      ((room h).grade z.left z.right z.positive hz (symmetric z) (all z _) (all z _)) _).trans
        (h.cap hj)⟩

variable (y : reply (packet h z hz))

def decode : z.Reply :=
  shrink (z.group R) ((base S w).receive z.left z.right z.positive (hz.trans h.limit) R []
    (Room.limitReply (packet h z hz).val.val y))

theorem decode_compact : Compact (z.q+z.q*s) (decode h z hz y) := shrink_compact _ _

theorem decode_good (hy : valid (packet h z hz) y) : z.Good (s := s) (decode h z hz y) := by
  refine ⟨?_,decode_compact h z hz y⟩
  unfold decode
  rw [Room.limitReply_eq _ _ hy,shrink_exact]
  have ht := (base S w).receive_exact z.left z.right z.positive (hz.trans h.limit) R []
    empty y hy.1
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct] at ht
  exact ht.trans (by
    have hi : Function.Injective (Wreath.map (Fin z.q) (MonoidHom.id G)) := fun _ _ e => e
    rw [← Set.image_inter hi,Set.preimage_image_eq _ hi])

end SplitFrame
end GI.LogSquared.Wide
end
