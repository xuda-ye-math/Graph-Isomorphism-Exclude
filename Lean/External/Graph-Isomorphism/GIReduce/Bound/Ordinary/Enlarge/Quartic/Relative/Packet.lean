module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Compose
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Scale
public import GIReduce.Bound.Quartic.Driver.Accounting

@[expose] public section

/-!
# Converting a projected dialogue to ordinary short requests

The number of calls keeps the local price. The work for all conversions
uses only the uniform call bound. Thus changing the local call exponent
with the degree does not change the quartic work exponent.
-/

namespace GI.Vector.Homogeneous.Terminal.Stage

open GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Bound GI.Quartic

variable {G L α : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L}
    {j : Internal d} {F : Frame j} {q : Rules} {r : Rates} {H : Hint d R μ}
    {good : α → Prop} {u a : ℕ} {w b : Monomial}

def expense (r : Rates) (w b : Monomial) :=
  w.plus (b.product ((Table.cost r).work.substitute r.localPrice.bits))

theorem sound (z : Stage d n r R μ good u a) (h : Limits F q r H n) (f : F.ShortAnswers q)
    (hf : ∀ v ∈ (run h z.body).requests f, v.val.Good (f v)) :
    good ((run h z.body).run f) := by
  rw [run,Query.run_substitute]
  apply z.valid
  intro v hv
  refine convert_projected h f v ((z.priced _).2.2 v hv) ?_
  intro x hx
  apply hf
  rw [run,Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨v,hv,hx⟩

theorem expense_bound (hd : 5 ≤ d) (hn : 2 ≤ n) (hc : a ≤ b.eval (requestScale d) n) :
    w.eval (workScale d) n +
        a * (Table.cost r).work.eval (Scales.mk d).F (r.localPrice.bits.eval (Scales.mk d).P n) ≤
      (expense r w b).eval (workScale d) n := by
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  rw [Monomial.product_eval,Monomial.substitute_eval]
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (hc.trans (b.monotone (request_le_work d) le_rfl))
    ((Table.cost r).work.monotone (old_work_le hd)
      (r.localPrice.bits.monotone ((original_threshold hd).trans (request_le_work d)) le_rfl))

theorem converted (z : Stage d n r R μ good (w.eval (workScale d) n) a)
    (h : Limits F q r H n) (f : F.ShortAnswers q)
    (hd : 5 ≤ d) (hn : 2 ≤ n) (hc : a ≤ b.eval (requestScale d) n) :
    Query.Within (fun x => x.val.measure) f (run h z.body)
      ⟨(expense r w b).eval (workScale d) n,a,(r.localPrice.bits.eval (Scales.mk d).P n)^14⟩ := by
  let m := r.localPrice.bits.eval (Scales.mk d).P n
  have he := Query.Within.substitute (z.priced (Query.induced (convert h) f))
    (inner := (Table.cost r).limits (Scales.mk d) m)
    (fun v hv => Prices.within_mono (convert_priced h v f hv) hv)
  refine ⟨he.1.trans (expense_bound hd hn hc),he.2.1.trans ?_,fun x hx => (he.2.2 x hx).trans ?_⟩
  · change a * ((Scales.mk d).P ^ 0 * m ^ 0) ≤ a
    simp only [pow_zero,mul_one,le_rfl]
  change (Scales.mk d).P ^ 0 * m ^ 14 ≤ m ^ 14
  rw [pow_zero,one_mul]

end GI.Vector.Homogeneous.Terminal.Stage
