module

public import GIMachine.First.Quartic.Projection.Inflation.Walk.Engine

@[expose] public section

/-!
# Opening a plan

The first frame names the terminal denominator. Its unframed value
follows the saved question in the entry call. The rest of the plan
is transferred to the queue in its execution order.
-/

namespace GI.RAM.QuarticProjection.Inflation.Walk

open Formula GI.RAM.Quartic.Aligned.Common

structure Open (k : ℕ) where
  code : Program
  cost : ℕ → ℕ
  poly : Poly cost
  run : ∀ (s : State) (x b todo : Bits) (n : ℕ), ready k s → s.reg (queue k) = [] →
    x.length ≤ n → (Driver.frame b ++ todo).length ≤ n →
    RunsTo code ((held k s x).set 0 (Driver.frame b ++ todo))
      (active k s x todo (Driver.frame x ++ b)) (cost n)

theorem opening (k : ℕ) : Nonempty (Open k) := by
  obtain ⟨p,c,hc,r⟩ := (Fields.skip_word Word.snd).assign₂ (dst := queue k)
    (table := 0) (base := scratch k) (by unfold queue scratch; omega) (by unfold scratch; omega)
  obtain ⟨q,d,hd,u⟩ := ((Fields.frame_word Word.snd).append
    (Fields.first_word Word.fst)).assign₂ (dst := 0) (table := saved k) (base := scratch k)
    (by unfold scratch; omega) (by unfold saved scratch; omega)
  refine ⟨⟨.seq p q,_,((Poly.const 1).add hc).add hd,?_⟩⟩
  intro s x b todo n hr he hx hw
  let l := Driver.frame b ++ todo
  have r₁ := r (active k s x [] l) n
    (by rw [rows]; exact Nat.zero_le _) hw (available hr _ _ _)
  rw [row_set] at r₁
  change RunsTo p _ (active k s x (Fields.skip l) l) _ at r₁
  rw [show Fields.skip l = todo from Fields.skip_frame _ _,empty he] at r₁
  have r₂ := u (active k s x todo l) n hw (by rw [hold]; exact hx) (available hr _ _ _)
  rw [reply_set] at r₂
  change RunsTo q _ (active k s x todo
    (Driver.frame ((active k s x todo l).reg (saved k)) ++ Fields.first l)) _ at r₂
  rw [hold,show Fields.first l = b from Fields.first_frame _ _] at r₂
  exact r₁.seq r₂

end GI.RAM.QuarticProjection.Inflation.Walk
