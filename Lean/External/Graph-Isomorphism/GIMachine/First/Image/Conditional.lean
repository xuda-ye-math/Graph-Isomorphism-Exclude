module

public import GIMachine.First.Image.Membership

@[expose] public section

/-!
# Computation on a restricted branch

A computed indicator restricts the semantic input type seen by each arm.
The machine tests the indicator, clears its temporary register and invokes
the chosen arm on the original state.
-/

noncomputable section

namespace GI.RAM.First.Image

open Formula

variable {α β : Type} {Γ : Context α} {P Q : α → Prop} {n : α → ℕ}
  {xs : (a : α) → List (GI.Faithful.Perm (n a))}

theorem PermList.reindex (h : PermList Γ xs) (e : β → α) :
    PermList (Γ.reindex e) (fun b => xs (e b)) := Word.reindex h e

theorem bit_not (h : Num Γ (fun a => bit (P a))) :
    Num Γ (fun a => bit (¬ P a)) := by
  apply ((Num.const Γ 1).sub h).congr
  intro a
  by_cases p : P a <;> simp [bit, p]

theorem bit_and (h : Num Γ (fun a => bit (P a))) (g : Num Γ (fun a => bit (Q a))) :
    Num Γ (fun a => bit (P a ∧ Q a)) := by
  apply (h.mul g).congr
  intro a
  by_cases p : P a
  · rw [bit_true p,one_mul,and_iff_right p]
  · rw [bit_false p,zero_mul,bit_false (fun h => p h.1)]

theorem bit_isZero (h : Num Γ n) : Num Γ (fun a => bit (n a = 0)) := by
  apply (h.iteEq (Num.const Γ 0) (Num.const Γ 1) (Num.const Γ 0)).congr
  intro a
  by_cases p : n a = 0 <;> simp [bit, p]

theorem cases_word {f : α → Bits} (h : Num Γ (fun a => bit (P a)))
    (yes : Word (Γ.reindex (@Subtype.val α P)) (fun a => f a.val))
    (no : Word (Γ.reindex (@Subtype.val α (fun a => ¬P a))) (fun a => f a.val)) :
    Word Γ f := by
  apply h.ones.stage
  intro L
  obtain ⟨p,b,hb,left⟩ := yes ⟨L.reg,L.dst,L.base,L.below,L.output,L.apart⟩
  obtain ⟨q,c,hc,right⟩ := no ⟨L.reg,L.dst,L.base,L.below,L.output,L.apart⟩
  refine ⟨.branch (.empty L.base) (.seq (clear L.base) q) (.seq (clear L.base) p), _,
    ((((Poly.const 2).mul Poly.input).add (Poly.const 3)).add hb).add hc, ?_⟩
  intro s x t a le
  have done := clear_exec (s.set L.base (ones (bit (P x)))) L.base _ (State.set_here ..)
  rw [State.set_set, s.set_eq (a.free _ le_rfl)] at done
  by_cases hx : P x
  · have test : (Test.empty L.base).eval (s.set L.base (ones (bit (P x)))) = false := by
      simp [Test.eval,bit_true hx, ones]
    have run := left s ⟨x,hx⟩ t ⟨a.read,a.bound,a.free⟩
    exact (RunsTo.choose_no test (done.within.seq run)).mono (by omega)
  · have test : (Test.empty L.base).eval (s.set L.base (ones (bit (P x)))) = true := by
      simp [Test.eval,bit_false hx, ones]
    have run := right s ⟨x,hx⟩ t ⟨a.read,a.bound,a.free⟩
    exact (RunsTo.choose_yes test (done.within.seq run)).mono (by omega)

end GI.RAM.First.Image
