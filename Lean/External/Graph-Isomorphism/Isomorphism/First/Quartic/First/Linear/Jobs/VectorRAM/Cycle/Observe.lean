module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cycle.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Advance

@[expose] public section

/-!
# Observing a round and its continuing branch

The state and the output are distinct word formulas. A terminal
round preserves the state, whereas a continuing round produces
no output and replaces both generator lists.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

open GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)

namespace Cycle

open GI.Quartic

variable {q : Jobs.Transport.Query}

abbrev Observed (Γ : Context α) (x : α → Jobs.Transport.Query)
    (s : ∀ i, State (x i)) :=
  Word Γ (fun i => packet (x i) (step (x i) (s i))) ∧
  Word Γ (fun i => emit (x i) (s i))

theorem branch {s : ∀ i, State (x i)} {P : α → Prop} (flag : Num Γ (fun i => bit (P i)))
    (yes : Observed (Γ.reindex (@Subtype.val α P)) (fun i => x i.val) (fun i => s i.val))
    (no : Observed (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (fun i => x i.val)
      (fun i => s i.val)) :
    Observed Γ x s :=
  ⟨cases_word flag yes.1 no.1,cases_word flag yes.2 no.2⟩

theorem frozen {s : ∀ i, State (x i)} (known : Recorded Γ x s)
    (y : ∀ i, (x i).A.PreparedTest) (eq : ∀ i, (s i).round = .inl (y i))
    (word : Word Γ (fun i => code (x i) (y i))) :
    Observed Γ x s := by
  constructor
  · apply known.write.congr
    intro i
    rw [step,eq]
  · apply word.congr
    intro i
    rw [emit,eq]

theorem found {q : Jobs.Transport.Query} {c : q.A.Candidate} (ne : c.scan ≠ none) :
    ∃ r, c.scan = some r := by
  cases eq : c.scan with
  | none => exact (ne eq).elim
  | some r => exact ⟨r,rfl⟩

variable (input : Ready Γ x) (s : ∀ i, State (x i)) (known : Recorded Γ x s)

include input known

theorem first_list : Word Γ (fun i => listWord (x i) (first (s i)).gens) :=
  Atom.Probe.short (fun i => Initial.view (x i)) (fun i => (s i).base.gens)
    input.data.degree known.base

theorem immediate_case (hit : ∀ i, (first (s i)).scan ≠ none) : Observed Γ x s := by
  choose r eq using fun i => found (c := first (s i)) (hit i)
  exact frozen known (fun i => .inr (r i)) (fun i => immediate (s i) (r i) (eq i))
    (Cuts.output input (fun i => first (s i)) (first_list input s known) r eq)

variable (h : ∀ i, (s i).OneType)

include h

theorem radical :
    Word Γ (fun i => listWord (x i) (rad (s i) (h i)).rows.gens) :=
  Projected.radical input s (fun i => (s i).central (h i)) (input.central s known h)

theorem check : Num Γ (fun i => bit (done (s i) (h i))) :=
  input.check s known (fun i => rad (s i) (h i)) (radical input s known h)

theorem continuing (e : ∀ i, (first (s i)).scan = none)
    (he : ∀ i, ¬done (s i) (h i)) : Observed Γ x s := by
  have b := input.advance s known h (fun i => rad (s i) (h i)) (radical input s known h) he
  constructor
  · apply b.write.congr
    intro i
    rw [step,advance _ (e i) (h i) (he i)]
  · apply (Word.const Γ []).congr
    intro i
    rw [emit,advance _ (e i) (h i) (he i)]

end Cycle

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

