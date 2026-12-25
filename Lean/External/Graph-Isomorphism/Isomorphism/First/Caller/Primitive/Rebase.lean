module

public import Isomorphism.First.Caller.Primitive.Interface

@[expose] public section

/-!
# Reindexing requests without executing extra instructions

The block stores no proof objects. A pointwise translation of request
annotations preserving the bit port leaves the exact cost and every
machine state unchanged.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive

open GI.RAM GI.RAM.First.Sweep GI.Tables

section

variable {I J : Type*} {P : I → State → State → Prop} {Q : J → State → State → Prop}
    (g : I → J) (hg : ∀ i s t, P i s t → Q (g i) s t)
    {s t : State} {b : Block} {l : List I} {n : ℕ}

include hg in
theorem relabel_eval (h : Block.Eval P b s t n l) : Block.Eval Q b s t n (l.map g) := by
  induction h with
  | basic h => exact .basic h
  | call h => exact .call (hg _ _ _ h)
  | seq _ _ ih jh => rw [List.map_append]; exact .seq ih jh
  | branch _ ih => exact .branch ih
  | stop h => exact .stop h
  | step h _ _ ih jh => rw [List.map_append]; exact .step h ih jh

include hg in
theorem relabel (h : LocalRun P b s t l n) : LocalRun Q b s t (l.map g) n := by
  obtain ⟨m,he,hm⟩ := h
  exact ⟨m,relabel_eval g hg he,hm⟩

end

variable {d k : ℕ} {r : Rates} {α : Type} (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (e : ℕ) (f : w.FirstReplies h hf (Fixed.Power.rates r e))
    (D : Dialogue r w h hf α)

abbrev liftQuestion (r : Rates) :=
  Fixed.Power.forward (w.firstBase h hf) r (w.firstTable h hf) e
    (Fixed.Power.here (w.firstBase h hf) (w.firstTable h hf) e)

abbrev induced :=
  Fixed.Power.induced (w.firstBase h hf) r (w.firstTable h hf) e
    (Fixed.Power.here (w.firstBase h hf) (w.firstTable h hf) e) f

abbrev shifted :=
  Fixed.Power.resize (w.firstBase h hf) r (w.firstTable h hf) e
    (Fixed.Power.here (w.firstBase h hf) (w.firstTable h hf) e) D

theorem induced_good
    (hv : ∀ q : w.FirstTask h hf (Fixed.Power.rates r e), q.val.Good w.p (f q)) :
    ∀ q : w.FirstTask h hf r, q.val.Good w.p (induced w h hf e f q) :=
  fun q => hv (liftQuestion w h hf e r q)

theorem shift_run {s t : State} {b : Block} {n : ℕ}
    (hr : LocalRun (Resolve.rawPort k w h hf (induced w h hf e f)) b s t
      (D.requests (induced w h hf e f)) n) :
    LocalRun (Resolve.rawPort k w h hf f) b s t ((shifted w h hf e D).requests f) n := by
  rw [shifted,Fixed.Power.resize_requests]
  exact relabel (liftQuestion w h hf e r) (fun _ _ _ hi => hi) hr

theorem shift_work (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10) :
    work w h hf f x (shifted w h hf e D) = work w h hf (induced w h hf e f) x D := by
  rw [work,cost,shifted,Fixed.Power.resize_cost,Fixed.Power.resize_requests,List.map_map]
  rfl

end GI.Graph.FirstPlans.Frame.Layers.Primitive
