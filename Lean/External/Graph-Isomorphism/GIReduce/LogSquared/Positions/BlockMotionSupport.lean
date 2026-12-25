module

public import GIReduce.LogSquared.Positions.BlockMotionAction

@[expose] public section

/-!
# A central primitive idempotent has just one destination
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

namespace FieldAction
variable {I H : Type} [Group H] {K : I → Type} [∀ i, Field (K i)]
    (C : FieldAction K H)
    [DecidableEq I]

def Hits (i j : I) (g : H) : Prop := C.send g (Pi.single i 1) j = 1

theorem exists_hit (i : I) (g : H) : ∃ j, C.Hits i j g := by
  by_contra! hn
  have h : C.send g (Pi.single i 1) = 0 := by
    funext j
    have hi : IsIdempotentElem (C.send g (Pi.single i 1) j) := by
      unfold IsIdempotentElem
      rw [← Pi.mul_apply,← map_mul,← Pi.single_mul,one_mul]
    exact hi.eq_zero_or_one.resolve_right (hn j)
  have e := C.mul g g⁻¹ (Pi.single i 1)
  rw [mul_inv_cancel,C.id,h,map_zero] at e
  exact one_ne_zero (α := K i) (by simpa only [Pi.single_eq_same,Pi.zero_apply] using congrFun e i)

variable {C} {g h : H} {i j l : I}

theorem Hits.read (a : C.Hits i j g) (x : ∀ i, K i) :
    C.send g (Pi.single i (x i)) j = C.send g x j := by
  have he : Pi.single i (x i) = Pi.single i 1 * x := by rw [← Pi.single_mul_left,one_mul]
  rw [he,map_mul,Pi.mul_apply,show C.send g (Pi.single i 1) j = 1 from a,one_mul]

theorem Hits.source (a : C.Hits i j g) (b : C.Hits l j g) : i = l := by
  by_contra hn
  have he := a.read (Pi.single l 1)
  rw [Pi.single_eq_of_ne hn,Pi.single_zero,map_zero,Pi.zero_apply,
    show C.send g (Pi.single l 1) j = 1 from b] at he
  exact zero_ne_one he

theorem Hits.trans (a : C.Hits i j g) (b : C.Hits j l h) : C.Hits i l (g*h) := by
  unfold Hits
  rw [C.mul,← b.read,show C.send g (Pi.single i 1) j = 1 from a]
  exact b

theorem hit_one (C : FieldAction K H) (i : I) : C.Hits i i 1 := by
  unfold Hits
  rw [C.id,Pi.single_eq_same]

theorem Hits.reverse (a : C.Hits i j g) : C.Hits j i g⁻¹ := by
  obtain ⟨l,b⟩ := C.exists_hit j g⁻¹
  have e := a.trans b
  rw [mul_inv_cancel] at e
  rwa [e.source (C.hit_one l)]

theorem Hits.target (a : C.Hits i j g) (b : C.Hits i l g) : j = l :=
  a.reverse.source b.reverse

end FieldAction

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

