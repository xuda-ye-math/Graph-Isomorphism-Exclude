module

public import GIMachine.Quartic.Solvable.Stack.Encoding
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Compiling one stack transition

The active case branches on the command tag and pushes the old
input only for a genuine request. On return the top frame provides
the parent input, while the linking invariant identifies the reply
needed by the continuation formula.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Stack

open Formula Labels Machine

variable {J : Type 1} {D : Spec J} {α : Type} {Γ : Context α}

namespace Machine

theorem split (m : α → Machine D) (h : Word Γ (fun a => (m a).word)) :
    Word Γ (fun a => (m a).data) ∧ Word Γ (fun a => saved D (m a).stack) :=
  readPair ((h.drop (Num.const Γ 1)).congr (fun _ => rfl))

theorem test (m : α → Machine D) (h : Word Γ (fun a => (m a).word)) :
    Num Γ (fun a => Image.bit ((m a).active = true)) := by
  apply (h.iteTop (Word.const Γ (ones 1)) (Word.const Γ (ones 0))).congr
  intro a
  simp only [word,List.headD_cons]
  by_cases e : (m a).active = true <;> simp [Image.bit,e]

theorem active_step (m : Machine D) (h : m.active = true) :
    let cmd := D.command m.current
    let stack := saved D m.stack
    (if cmd.headD false then true :: pair (cmd.drop 1) (pair (D.input m.current) stack)
      else false :: pair (cmd.drop 1) stack) = m.step.word := by
  obtain ⟨x,b,l⟩ := m
  change b = true at h
  subst b
  dsimp only
  rw [step]
  symm
  split <;> rename_i e <;> simp [Spec.command,e,word,data,saved]

theorem idle (m : Machine D) (h : m.active = false) (he : m.stack = []) : m.step = m := by
  obtain ⟨x,b,l⟩ := m
  change b = false at h
  change l = [] at he
  subst b l
  rfl

theorem return_step (m : Machine D) (h : m.active = false)
    (p : Pending D) (l : List (Pending D)) (he : m.stack = p :: l) :
    m.step.word = true :: pair (D.input p.resume) (saved D l) := by
  obtain ⟨x,b,r⟩ := m
  change b = false at h
  change r = p :: l at he
  subst b r
  rfl

end Machine

namespace Runs

variable (r : Runs D) (m : α → Machine D) (hw : Word Γ (fun a => (m a).word))
include r hw

theorem active (h : ∀ a, (m a).active = true) :
    Word Γ (fun a => (m a).step.word) := by
  obtain ⟨val,stack⟩ := Machine.split m hw
  have hx : Word Γ (fun a => D.input (m a).current) :=
    val.congr fun a => by simp [data,h a]
  have cmd := r.down (fun a => (m a).current) hx
  have body := cmd.drop (Num.const Γ 1)
  have yes := (Word.bit Γ true).append (writePair body (writePair hx stack))
  have no := (Word.bit Γ false).append (writePair body stack)
  exact (cmd.iteTop yes no).congr fun a => active_step (m a) (h a)

variable {limit : α → ℕ} {target : α → Bits}
    (ok : ∀ a, (m a).Valid (limit a) (target a))
include ok

theorem resume (h : ∀ a, (m a).active = false)
    (p : α → Pending D) (l : α → List (Pending D)) (he : ∀ a, (m a).stack = p a :: l a) :
    Word Γ (fun a => (m a).step.word) := by
  obtain ⟨val,stack⟩ := Machine.split m hw
  have hy : Word Γ (fun a => D.output (p a).child) := by
    apply val.congr
    intro a
    have link := (ok a).2
    rw [he a,linked] at link
    simp only [data,h a,Bool.false_eq_true,↓reduceIte]
    exact link.1
  have parts : Word Γ (fun a => pair (D.input (p a).parent) (saved D (l a))) :=
    stack.congr fun a => by rw [he a,saved]
  obtain ⟨parent,rest⟩ := readPair parts
  have child := r.up (fun a => (p a).parent) (fun a => (p a).child) (fun a => (p a).resume)
    (fun a => (p a).link) parent hy
  exact ((Word.bit Γ true).append (writePair child rest)).congr
    fun a => (return_step (m a) (h a) (p a) (l a) (he a)).symm

theorem inactive (h : ∀ a, (m a).active = false) :
    Word Γ (fun a => (m a).step.word) := by
  have test : Num Γ (fun a => Image.bit ((m a).stack = [])) := by
    apply (Image.bit_isZero (Machine.split m hw).2.length).congr
    intro a
    rw [List.length_eq_zero_iff,saved_nil]
  refine Image.cases_word test ?_ ?_
  · let e := @Subtype.val α (fun a => (m a).stack = [])
    exact (hw.reindex e).congr fun a =>
      congrArg word (idle (m a.val) (h a.val) a.property).symm
  · let T := {a // ¬ (m a).stack = []}
    let e := @Subtype.val α (fun a => ¬ (m a).stack = [])
    have top : ∀ a : T, ∃ p l, (m a.val).stack = p :: l := by
      intro a
      cases eq : (m a.val).stack with
      | nil => exact (a.property eq).elim
      | cons p l => exact ⟨p,l,rfl⟩
    choose p l he using top
    exact r.resume (fun a => m (e a)) (hw.reindex e) (fun a => ok (e a))
      (fun a => h (e a)) p l he

theorem step : Word Γ (fun a => (m a).step.word) := by
  refine Image.cases_word (Machine.test m hw) ?_ ?_
  · let e := @Subtype.val α (fun a => (m a).active = true)
    exact r.active (fun a => m (e a)) (hw.reindex e) (fun a => a.property)
  · let e := @Subtype.val α (fun a => ¬ (m a).active = true)
    exact r.inactive (fun a => m (e a)) (hw.reindex e) (fun a => ok (e a))
      (fun a => Bool.eq_false_iff.mpr a.property)

end Runs
end GI.RAM.First.Quartic.Inflation.Solvable.Stack

