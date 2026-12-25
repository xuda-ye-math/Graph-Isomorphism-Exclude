module

public import GIReduce.Bound.Ordinary.Plain.Length

@[expose] public section

/-!
# A bounded faithful question in an ordinary dialogue

There is no condition on the original top. All top and index
bounds of this new request hold even when they are zero.
-/

namespace GI.Faithful.Ordinary.Plain

open GI.Bound

variable {d : ℕ} {j : Internal d} (F : Frame j) (c : Rules) (x : Input d) (hd : 5 ≤ d)

structure Allowed : Prop where
  bits : x.measure^14 ≤ c.prices.bits.eval (Scales.mk d).P j.measure
  degree : x.degree + 1 ≤ (F.maxLog + 1) * c.base.eval (Scales.mk d).P
    (Nat.clog 2 j.measure + 1)

variable {F c x}

theorem allowed (h : Allowed F c x) : F.Allowed c (request x hd) := by
  refine ⟨(length x hd).trans h.bits,?_,h.degree,?_⟩
  · rw [topLog]
    exact Nat.zero_le _
  · intro _
    rw [index]
    exact Nat.zero_le _

abbrev Question (F : Frame j) (c : Rules) := {x : Input d // Allowed F c x}

def ask (e : ℕ) (z : Question F c) :
    Query (fun u : F.Request c => u.val.Reply) z.val.Reply :=
  .charge (fee z.val hd e) <|
    .ask ⟨_,allowed hd z.property⟩ fun w => .done (recover z.val hd w)

variable (e : ℕ) (z : Question F c) (f : ∀ u : F.Request c, u.val.Reply)

theorem correct (h : ∀ u ∈ (ask hd e z).requests f, u.val.Good (f u)) :
    z.val.Good ((ask hd e z).run f) :=
  recover_good z.val hd _ (h ⟨_,allowed hd z.property⟩ (List.mem_cons_self ..))

theorem priced : (ask hd e z).localCost f ≤ z.val.measure^(exponent e) ∧
    ((ask hd e z).requests f).length = 1 := by
  refine ⟨?_,rfl⟩
  simp only [ask,Query.localCost,Nat.add_zero]
  exact fee_bound z.val hd e

end GI.Faithful.Ordinary.Plain
