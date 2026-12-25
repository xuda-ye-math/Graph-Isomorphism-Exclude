module

public import Isomorphism.Quartic.Affine.Descent.Effective
public import GIMachine.Quartic.Affine.Descent.Width

@[expose] public section

/-!
# Compiling an affine trace to an ordinary bit program

The control machine uses the generic private stack with no reachable
call port. Linking the empty port produces a single ordinary program.
The saved words stay below the registers available to the local step.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open Formula GI.RAM.First.Quartic.LabelStack GI.RAM.First.Affine.Control
open GI.RAM.QuarticProjection GI.RAM.QuarticProjection.Inflation.Linear

structure Transition (A : System) where
  degree : ℕ
  cap : ℕ
  input : Bits
  jump : Jump
  good : A degree cap input jump []

theorem bank_clean {k : ℕ} {s : State} (h : Clean k s) (w : Bits) :
    Clean (k+11) (bank k s w) := by
  intro j hj
  rw [bank,State.set_other _ (show j ≠ stack k by unfold stack; omega)]
  exact h j (by omega)

universe v

theorem Effective.compile {A : System} (h : Effective A)
    {ι : Type v} {d c : ι → ℕ} {x y : ι → Bits}
    (cert : ∀ i, Trace (A (d i) (c i)) (width (c i)) (x i) (y i) [] (moves (c i))) :
    Routine d c x y := by
  intro α e k
  obtain ⟨p,f,hf,run⟩ := h (α := Transition A) Transition.degree Transition.cap Transition.input
    Transition.jump Transition.good (k+11)
  have price : Poly (fun n => unitCost (f (n+width n)) (width n)) :=
    ((hf.comp (Poly.input.add width_poly)).add ((Poly.const 59).mul width_poly)).add (Poly.const 53)
  let blank := Program.op (.pop 0)
  refine ⟨(GI.RAM.First.Quartic.LabelStack.compile k (.basic p)).link blank,_,
    (price.mul moves_poly).add (Poly.const 20),?_⟩
  intro a n hn _ s hd hs
  have hw : width (c (e a)) ≤ width n :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)) _
  have hm : moves (c (e a)) ≤ moves n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
  let port := fun (_ : Empty) (_ _ : State) => False
  have exec := (cert (e a)).mono hw hm
  have steps : ∀ u j l, A (d (e a)) (c (e a)) u j l → u.length ≤ width n → ∀ w,
      Sweep.LocalRun port (.basic p) ((bank k s w).set 0 u) ((bank k s w).set 0 j.word)
        l (f (n+width n)) := by
    intro u j l hu hl w
    cases l with
    | cons q => cases q
    | nil =>
      exact Sweep.LocalRun.basic (run ⟨_,_,u,j,hu⟩ (n+width n)
        (hn.trans (Nat.le_add_right ..)) (hl.trans (Nat.le_add_left ..))
        _ ((s.set_other (show 26 ≠ stack k by unfold stack; omega) _).trans hd)
        (bank_clean hs w))
  obtain ⟨t,ev,ht⟩ := exec.execute (deg := k) (hs 1 (.inl (by decide)))
    (hs 2 (.inl (by decide))) steps (hs _ (.inr (by unfold stack; omega)))
  obtain ⟨b,code,hb⟩ := ev.realize (p := blank) (fee := fun _ => 0) (fun _ _ _ h => h.elim)
  exact ⟨b,code,hb.trans ht⟩

end GI.RAM.First.Quartic.Inflation.Affine.Descent
