module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets
public import Isomorphism.First.Quartic.Ordinary.Elementary.Confined
public import Isomorphism.First.Quartic.Ordinary.ActiveCharges.Growth

@[expose] public section

/-!
# Short-only traces of an ordinary row comparison

The comparison uses only the external channel. Its code must preserve
an arbitrary saved suffix. The price includes the frame measure, the
enumeration reserve, the initial word and the actual incoming replies.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

abbrev Question (a : Site) := a.R.Request a.t.rules

abbrev Log (a : Site) := List (Question a)

abbrev answer (a : Site) (q : Question a) := a.visible.answer q (a.f q)

abbrev channel (k : ℕ) (a : Site) :=
  schedule k a.d a.visible.question (answer a)

def mass (a : Site) (l : Log a) := (l.map (fun q => (answer a q).length + 1)).sum

def budget (a : Site) (x : Bits) (l : Log a) :=
  2 + a.d + a.j.measure + Timing.work a.d + x.length + mass a l

def Executes (k : ℕ) (a : Site) (p : Block) (u v : Bits) (l : Log a) (n : ℕ) : Prop :=
  ∀ w : Bits, ∃ m, Eval (channel k a) p (held u w) (held v w) l m ∧ m ≤ n

def Runs (k : ℕ) {α : Type} (a : α → Site) (u v : α → Bits) (l : ∀ i, Log (a i)) : Prop :=
  ∃ r : Routine, ∀ i, Executes k (a i) r.code (u i) (v i) (l i) (r.fee (budget (a i) (u i) (l i)))

variable {k : ℕ} {a : Site} {x y : Bits} {l r : Log a} {p : Block} {n : ℕ}

theorem mass_append (a : Site) (l r : Log a) : mass a (l ++ r) = mass a l + mass a r := by
  rw [mass,List.map_append,List.sum_append]
  rfl

theorem answer_le (q : Question a) (hq : q ∈ l) : (answer a q).length ≤ mass a l :=
  (Nat.le_succ _).trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun q => (answer a q).length + 1) hq))

theorem lower (a : Site) (u : Bits) (l : Log a) : 2 ≤ budget a u l := by
  unfold budget
  omega

theorem Executes.mono (h : Executes k a p x y l n) {m : ℕ} (hn : n ≤ m) :
    Executes k a p x y l m := by
  intro w
  obtain ⟨t,run,ht⟩ := h w
  exact ⟨t,run,ht.trans hn⟩

theorem Executes.length (h : Executes k a p x y l n) : y.length ≤ budget a x l + n := by
  obtain ⟨t,run,ht⟩ := h []
  rw [held_empty,held_empty] at run
  have g := ActiveCharges.growth run (witness k a.d) (i := 0) (by change 0 ≠ 34+k; omega)
  have h₁ : x.length ≤ budget a x l := by unfold budget; omega
  have h₂ : ∀ q ∈ l, (answer a q).length ≤ budget a x l := by
    intro q hq
    exact (answer_le q hq).trans (Nat.le_add_left _ _)
  exact (g (budget a x l) h₁ h₂).1.trans (Nat.add_le_add_left ht _)

theorem Executes.run (h : Executes k a p x y l n) (limit : ℕ) :
    Run a.visible a.P a.f a.node k a.d (p.substitute OrdinaryControl.submit)
      x y [] l limit (n*4) := by
  let u : Routine := ⟨p,n,0⟩
  have q : ElementaryControl.ConfinedRun a.visible a.f k a.d u x y l limit 1 := by
    intro w _
    simpa only [u,Routine.fee,pow_zero,mul_one] using h w
  simpa only [ElementaryControl.submitter,u,Routine.fee,pow_zero,mul_one] using
    q.execute a.P a.node

end GI.Quartic.OrdinaryRAM.Regular.RowFocus
