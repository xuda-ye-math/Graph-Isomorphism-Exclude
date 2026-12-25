module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Terminal.Request

@[expose] public section

/-!
# T2 with a cyclic normal subgroup of the numbered base

The old table prices apply unchanged. The full index of the base
is replaced by the index of the supplied cyclic subgroup. The
ambient order and auxiliary degree checks remain independent.
-/

namespace GI.Faithful.Ordinary.Frame.Mixed.Vector

open GI.Tables GI.Bound

variable {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G}

namespace Hint

variable (H : Hint R)

variable {j : Internal d} {F : Frame j} {t : Tables.Input G} {c : Rules} {r : Rates}

structure Limits (F : Frame j) (c : Rules) (r : Rates) (H : Hint R)
    (t : Tables.Input G) : Prop where
  bits : (r.localPrice.bits.eval (Scales.mk d).P (t.measure R))^14 ≤
    c.prices.bits.eval (Scales.mk d).P j.measure
  top : Nat.clog 2 (Nat.card G) ≤ F.scale * c.ambient.eval (Scales.mk d).P
    (Nat.clog 2 j.measure + 1)
  degree : r.auxiliary.eval (Scales.mk d).P (Nat.clog 2 (t.measure R)+1) + 1 ≤
    (F.maxLog + 1) * c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
  index : F.topLog = 0 → H.logIndex ≤ (d+2+Nat.clog 2 j.measure)^c.index

def fee (w : Tables.Question d G) (e : ℕ) :=
  w.measure R^(3+e) + (H.request w).measure^(8+e)

theorem fee_bound (w : Tables.Question d G) (e : ℕ) :
    H.fee w e ≤ w.measure R^(Table.exponent e) :=
  Size.plus ((by decide : 2 ≤ 16).trans (w.problem.min_measure _)) (le_refl _)
    ((Nat.pow_le_pow_left (H.length w) _).trans_eq (pow_mul _ 14 (8+e)).symm)

variable {H} (h : Limits F c r H t) (w : r.Request R t)

theorem allowed (h : Limits F c r H t)
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R)) :
    F.Allowed c (H.request w.val) :=
  ⟨(H.length w.val).trans ((Nat.pow_le_pow_left hw 14).trans h.bits),
    (H.top_log w.val).le.trans h.top,(Nat.succ_le_succ w.property).trans h.degree,
    fun hz => H.index.le.trans (h.index hz)⟩

def convert (h : Limits F c r H t) (w : r.Request R t) :
    Query (fun z : F.Request c => z.val.Reply) w.val.Reply :=
  if hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R) then
    .charge (H.fee w.val r.operation) <|
      .ask ⟨H.request w.val,allowed w h hw⟩ fun z => .done (H.recover w.val z)
  else .done none

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem convert_correct
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R))
    (hf : ∀ u ∈ (convert h w).requests f, u.val.Good (f u)) :
    w.val.Good s ((convert h w).run f) := by
  simp only [convert,dite_eq_left hw] at hf ⊢
  exact H.recover_good w.val _ (hf _ (List.mem_cons_self ..))

theorem convert_priced
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R)) :
    Query.Within (fun u => u.val.measure) f (convert h w)
      ((Table.cost r).limits (Scales.mk d) (w.val.measure R)) := by
  simp only [convert,dite_eq_left hw]
  simp only [Query.Within,Query.localCost,Query.requests,
    Nat.add_zero,Prices.limits,Table.cost,Monomial.eval,pow_zero,one_mul]
  refine ⟨H.fee_bound w.val r.operation,le_refl _,?_⟩
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact H.length w.val

variable (T : Tables.Reduction r d)

def run : Query (fun u : F.Request c => u.val.Reply) (Tables.Answer G) :=
  (T.expand R t).substitute (convert h)

theorem correct (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (run h T).requests f, u.val.Good (f u)) :
    t.Good s ((run h T).run f) := by
  rw [run,Query.run_substitute]
  apply ht
  intro w hw
  refine convert_correct h w f ((hp R t _).2.2 w hw) ?_
  intro u hu
  apply hf
  rw [run,Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨w,hw,hu⟩

theorem priced (hd : 5 ≤ d) (hp : T.Priced) :
    Query.Within (fun u => u.val.measure) f (run h T)
      ((Table.price r).limits (Scales.mk d) (t.measure R)) := by
  apply Prices.within_substitute (show 2 ≤ d by omega) ((by decide : 2 ≤ 16).trans (t.min_measure R))
    (T.mixed R t hd hp _)
  exact fun w hw => convert_priced h w f hw

end Hint

end GI.Faithful.Ordinary.Frame.Mixed.Vector
