module

public import Isomorphism.SingleExponential.Auxiliary.Double.Pending
public import Isomorphism.SingleExponential.Auxiliary.Double.Physical
public import Isomorphism.SingleExponential.Auxiliary.Components.Fresh

@[expose] public section

/-!
# Routing ordinary comparisons and delayed movement entries

Each delayed comparison uses the fitted forest and its compressed
subgroup generators. Its payload supplies the two original lift tables.
Recompute both tables on these generators before passing the translated
job to the ordinary routine.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open Adaptive

variable {c : ℕ}

theorem Pending.run {α : Type} {Γ : Context α} {steps : entries.Steps c}
    (p : α → Pending) (x : ∀ i, (p i).Frame) (a : ∀ i, Displayed (x i))
    (v : Visible (entries.encoding steps) Γ (fun i => (p i).node (x i)))
    (masks : Word Γ (fun i => DomainWire.encode (a i))) :
    HandlesInstruction (entries.encoding steps) Γ (fun i => (p i).node (x i))
      (fun i => (p i).delegate (x i) (a i)) := by
  have data : Read Γ (fun i => (p i).e) :=
    Read.of_payload ((v.data.drop (Num.const _ 1)).congr fun _ => rfl)
  have child := Read.next (p := p) x data v.degree v.coset
  exact Pending.handles p x a v masks (child.job v.degree (fun i => (p i).series _ (a i)))

abbrev Routine (c : ℕ) :=
  ∀ (j : Double.Job) (x : Frame history j.charged),
    Displayed x → (entries.ordinary j x).Instruction entries.normal c

namespace Routine

variable (f : Routine c)

def steps : entries.Steps c
  | ⟨.inl j, x⟩, d => f j x d
  | ⟨.inr p, x⟩, d => p.delegate x d

abbrev plan := entries.contract (steps f)
abbrev wire := entries.encoding (steps f)

/-- All comparisons requested by an ordinary step use at most the original ambient
parameter. The delayed branches satisfy the same bound with equality. -/
def Preserves : Prop :=
  ∀ (j : Double.Job) (x : Frame history j.charged) (d : Displayed x) (r : (plan f).Job),
    r ∈ (plan f).requests (entries.ordinary j x) (f j x d) →
      entries.space (Contract.Job.node (plan f) r).p ≤ j.env

theorem preserves (h : Preserves f) : (plan f).Preserves entries.space := by
  rintro ⟨j,x⟩ d r hr
  cases j with
  | inl j => exact h j x d r hr
  | inr p =>
    change r ∈ [.restrict (p.child x d) (p.parts x d)] at hr
    rw [List.mem_singleton] at hr
    subst r
    exact (p.env_eq x d).le

def Renders : Prop :=
  ∀ {α : Type} {Γ : Context α} (j : α → Double.Job)
    (x : ∀ i, Frame history (j i).charged) (a : ∀ i, Displayed (x i)),
    Visible (wire f) Γ (fun i => entries.ordinary (j i) (x i)) →
    Word Γ (fun i => DomainWire.encode (a i)) →
    HandlesInstruction (wire f) Γ (fun i => entries.ordinary (j i) (x i))
      (fun i => f (j i) (x i) (a i))

/-- A uniform routine on a family of nodes, without revealing the
constructor of any of the remaining requests. -/
private def On {α : Type} (Γ : Context α) (y : α → Node history entries.read) : Prop :=
  ∀ a : ∀ i, entries.normal (y i),
    Visible (wire f) Γ y → Word Γ (fun i => DomainWire.encode (a i)) →
    HandlesInstruction (wire f) Γ y (fun i => steps f (y i) (a i))

private def isMove (x : Node history entries.read) : Prop :=
  (entries.data x.p).headD false = true

private theorem asMove (x : Node history entries.read) (h : isMove x) :
    ∃ (p : Pending) (y : p.Frame), x = p.node y := by
  rcases x with ⟨j | p,y⟩
  · cases h
  · exact ⟨p,y,rfl⟩

private theorem asJob (x : Node history entries.read) (h : ¬ isMove x) :
    ∃ (j : Double.Job) (y : Frame history j.charged), x = entries.ordinary j y := by
  rcases x with ⟨j | p,y⟩
  · exact ⟨j,y,rfl⟩
  · exact (h rfl).elim

private theorem dispatch {α : Type} {Γ : Context α} {x : α → Node history entries.read}
    (h : Renders f) (v : Visible (wire f) Γ x) :
    Num Γ (fun i => bit (isMove (x i))) ∧
    On f (Γ.reindex (@Subtype.val α (fun i => isMove (x i)))) (fun i => x i.val) ∧
    On f (Γ.reindex (@Subtype.val α (fun i => ¬ isMove (x i)))) (fun i => x i.val) := by
  refine ⟨?_, ?_, ?_⟩
  · apply (v.data.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
    intro i
    change (if (entries.data (x i).p).headD false then [true] else ([] : Bits)).length = _
    unfold isMove
    cases (entries.data (x i).p).headD false <;> simp [bit]
  · choose p y eq using fun i : {i // isMove (x i)} => asMove _ i.property
    rw [show (fun i : {i // isMove (x i)} => x i.val) = (fun i => (p i).node (y i))
      from funext eq]
    exact fun a => Pending.run p y a
  · choose j y eq using fun i : {i // ¬ isMove (x i)} => asJob _ i.property
    rw [show (fun i : {i // ¬ isMove (x i)} => x i.val) =
      (fun i => entries.ordinary (j i) (y i)) from funext eq]
    exact fun a => h j y a

theorem restrictor (h : Renders f) : Restrictor (wire f) := by
  intro α Γ x a v masks seen todo cut log
  obtain ⟨test, left, right⟩ := dispatch f h v
  apply cases_word (P := fun i => isMove (x i)) test
  · let e := @Subtype.val α (fun i => isMove (x i))
    exact left (fun i => a (e i)) (v.reindex e) (masks.reindex e)
      (seen ∘ e) (todo ∘ e) (fun i => cut (e i)) (log.reindex e)
  · let e := @Subtype.val α (fun i => ¬ isMove (x i))
    exact right (fun i => a (e i)) (v.reindex e) (masks.reindex e)
      (seen ∘ e) (todo ∘ e) (fun i => cut (e i)) (log.reindex e)

abbrev solver := Double.reduction (entries.solve (steps f))

theorem physical (h : Preserves f) (r : Renders f) : Physical (solver f) :=
  Double.Realizes.physical (entries.realizes (steps f) (preserves f h) entries_size
    (restrictor f r))

end Routine

end GI.RAM.Auxiliary.SingleExponential.Components
