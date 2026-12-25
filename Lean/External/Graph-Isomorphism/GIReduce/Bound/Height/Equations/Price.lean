module

public import GIReduce.Bound.Height.Equations.Split

@[expose] public section

/-!
# Local prices of the elementary split

At most one local top computation is paid. The exact work and number
of short requests of an active callback are added only if that callback
is taken.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.EquationTop

open GI.Bound GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j i : Internal d} {F : Frame j} {R : Frame i} {hd : 5 ≤ d}
    {q C : Rules} {u v : Monomial}
    (T : F.EquationTop hd k q u v) (B : R.Bridge F C q)
    (g : ∀ e : F.Equation hd k, R.ShortProgram C e.Reply)
    (x : Call F hd k) (f : R.ShortAnswers C)

theorem view_cost :
    ((T.split B g x).view f).localCost (B.see f) ≤ u.eval (Scales.mk d).F j.measure ∧
    (((T.split B g x).view f).requests (B.see f)).length ≤ v.eval (Scales.mk d).P j.measure := by
  unfold split
  cases x.request.branch with
  | top t => exact T.priced x t (B.see f)
  | active z ha => exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem split_cost :
    (T.split B g x).body.localCost f ≤ u.eval (Scales.mk d).F j.measure +
      (((T.split B g x).visits f).map (fun e => (g e).localCost f)).sum ∧
    ((T.split B g x).body.requests f).length ≤ v.eval (Scales.mk d).P j.measure +
      (((T.split B g x).visits f).map (fun e => ((g e).requests f).length)).sum := by
  rw [(T.split B g x).work,(T.split B g x).calls]
  have h := T.view_cost B g x f
  exact ⟨Nat.add_le_add_right h.1 _,Nat.add_le_add_right h.2 _⟩

theorem split_scope {j₀ : Internal d} {D : Frame j₀} (h : D.Scope F copySize) :
    (T.split B g x).body.localCost f ≤ (u.substitute copySize).eval (Scales.mk d).F j₀.measure +
      (((T.split B g x).visits f).map (fun e => (g e).localCost f)).sum ∧
    ((T.split B g x).body.requests f).length ≤
      (v.substitute copySize).eval (Scales.mk d).P j₀.measure +
      (((T.split B g x).visits f).map (fun e => ((g e).requests f).length)).sum := by
  have hm := h.measure
  have hm' : j.measure ≤ copySize.eval (Scales.mk d).F j₀.measure := by
    simpa [copySize,Monomial.eval] using hm
  rw [Monomial.substitute_eval,Monomial.substitute_eval]
  obtain ⟨hw,hc⟩ := T.split_cost B g x f
  exact ⟨hw.trans (Nat.add_le_add_right (u.mono_size _ hm') _),
    hc.trans (Nat.add_le_add_right (v.mono_size _ hm) _)⟩

end GI.Faithful.Ordinary.Frame.EquationTop
