module

public import GIReduce.Bound.Ordinary.Layers.Target

@[expose] public section

/-!
# Initializing mixed descent from the upper answer

The incoming list is clipped and recompressed before any lifting.
This gives the length invariant on an arbitrary service response.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Tables GI.Bound GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d) (c : Rules)

theorem recovered_length (t : TopQuestion d) (B : Slice t.J)
    (hb : t.J.cover.denominator ≤ B.group) (z : (t.segment B hb).pureTop.Reply)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (t.recoverAt B hb ((t.segment B hb).read z)).answer = some a) :
    a.generators.length ≤ t.measure^108 := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp ha
  have hu := Adjust.liftPair_length (t.relations B) t.left t.right
    (RightAction.ofPerm t.faithful) (List.finRange t.points)
    (by rw [RightAction.toPerm_ofPerm]; exact t.faithful_injective) List.mem_finRange c
  rw [List.length_finRange,Fintype.card_fin] at hu
  apply hu.trans
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hq := Size.add h₂ t.points_bound t.points_bound
  have hgen := ((t.segment B hb).read_length z c hc).trans
    (Nat.pow_le_pow_left (t.segment_measure _ hb) 4)
  rw [← pow_mul] at hgen
  have hl := t.lists_le
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂
    (Size.plus h₂ hgen (Size.one (by omega))) (Size.one (by omega)))
    (Size.mul (Size.one h₂) (t.relations_bound B)))
    (Size.mul (Size.one h₂) (Size.mul hq hq))

variable (z : (frontier F hd c).pureTop.Reply)

def resume : (j.single hd).Pairs :=
  (j.single hd).recoverAt _ (start F hd c).ascending ((frontier F hd c).read z)

theorem resume_short : (j.single hd).ShortList (resume F hd c z) :=
  fun _ h => recovered_length (j.single hd) _ (start F hd c).ascending z h

theorem resume_valid (hz : (frontier F hd c).pureTop.Good z) :
    (j.single hd).Valid (start F hd c).last (resume F hd c z) :=
  ((j.single hd).initial _ (start F hd c).ascending ((frontier F hd c).read_good z hz).1).exact

def responseFee (e : ℕ) := (frontier F hd c).pureTop.measure^(8+e)

theorem response_price (e : ℕ) :
    responseFee F hd c e ≤ (reading e).eval (Scales.mk d).F j.measure := by
  rw [reading,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  apply Nat.pow_le_pow_left
  rw [packetPrice,Monomial.eval,pow_zero,one_mul]
  exact frontier_length F hd c

end GI.Faithful.Ordinary.Layers
