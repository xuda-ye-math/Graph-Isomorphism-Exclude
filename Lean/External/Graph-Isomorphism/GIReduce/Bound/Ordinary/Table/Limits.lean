module

public import GIReduce.Bound.Ordinary.Table.Packet
public import GIReduce.Table.Reduction

@[expose] public section

/-!
# Calling a table reducer inside an ordinary dialogue

The rate budget permits only a bounded request on an actual
trace. The interpreter checks that size before constructing a
dependent request. This handles arbitrary intermediate answers.
-/

namespace GI.Faithful.Ordinary.Table

open GI.Tables GI.Bound

variable {G : Type} [Group G] {d s : ℕ} {j : Internal d} {F : Frame j}
    {R : Numbered d s G} {t : Tables.Input G} {c : Rules} {r : Rates}

structure Limits (F : Frame j) (c : Rules) (r : Rates) (R : Numbered d s G)
    (t : Tables.Input G) : Prop where
  bits : (r.localPrice.bits.eval (Scales.mk d).P (t.measure R))^14 ≤
    c.prices.bits.eval (Scales.mk d).P j.measure
  top : Nat.clog 2 (Nat.card G) ≤ F.scale * c.ambient.eval (Scales.mk d).P
    (Nat.clog 2 j.measure + 1)
  degree : r.auxiliary.eval (Scales.mk d).P (Nat.clog 2 (t.measure R)+1) + 1 ≤
    (F.maxLog + 1) * c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
  index : F.topLog = 0 → Nat.clog 2 (Nat.card G) ≤ (d+2+Nat.clog 2 j.measure)^c.index

variable (h : Limits F c r R t) (w : r.Request R t)

theorem allowed (h : Limits F c r R t)
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R)) :
    F.Allowed c (request R w.val) := by
  refine ⟨(length R w.val).trans ((Nat.pow_le_pow_left hw 14).trans h.bits),?_,
    (Nat.succ_le_succ w.property).trans h.degree,?_⟩
  · rw [topLog]
    exact h.top
  rw [index]
  exact h.index

def convert (h : Limits F c r R t) (w : r.Request R t) :
    Query (fun u : F.Request c => u.val.Reply) w.val.Reply :=
  if hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R) then
    .charge (fee R w.val r.operation) <|
      .ask ⟨request R w.val,allowed w h hw⟩ fun z => .done (recover R w.val z)
  else .done none

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem convert_correct
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R))
    (hf : ∀ u ∈ (convert h w).requests f, u.val.Good (f u)) :
    w.val.Good s ((convert h w).run f) := by
  simp only [convert,dite_eq_left hw] at hf ⊢
  exact recover_good R w.val _ (hf _ (List.mem_cons_self ..))

def cost (r : Rates) : Prices :=
  ⟨⟨0,exponent r.operation⟩,⟨0,0⟩,⟨0,14⟩⟩

theorem convert_priced
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R)) :
    Query.Within (fun u => u.val.measure) f (convert h w)
      ((cost r).limits (Scales.mk d) (w.val.measure R)) := by
  simp only [convert,dite_eq_left hw]
  simp only [Query.Within,Query.localCost,Query.requests,
    Nat.add_zero,Prices.limits,cost,Monomial.eval,pow_zero,one_mul]
  refine ⟨fee_bound R w.val r.operation,le_refl _,?_⟩
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact length R w.val

end GI.Faithful.Ordinary.Table
