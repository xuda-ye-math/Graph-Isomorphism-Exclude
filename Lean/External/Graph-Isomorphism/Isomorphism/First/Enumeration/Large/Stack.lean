module

public import Isomorphism.First.Enumeration.Large.Source
public import Isomorphism.Enumeration.Intersections
public import Isomorphism.Enumeration.Overhead

@[expose] public section

/-!
# The faithful bit-RAM stack at the enumeration price

Compile the synchronous block, use the same full-window program at small
roots and failed candidates and enter the stack with no service parameter.
The table port receives the selected compressed answer.
-/

noncomputable section

namespace GI.Enumeration.Large

open GI.RAM GI.Graph.FirstPlans
open GI.Graph.FirstPlans.Alternative.Direct (inner registers payment dispatch enter finish_run)
open GI.Graph.FirstPlans.Alternative.Candidate (coefficient)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (lower)

variable {k : ℕ} {p : Faithful.Parameters} {S : ∀ d, 5 ≤ d → Expansion p d}

/-- The syntax is fixed by two finite operands. -/
def program (k : ℕ) (source : Block) : Program :=
  Driver.program registers (dispatch k (packed k (lower k source)))

/-- The local interval bound combines the two entry branches and pays
the logarithmic threshold test once per node. -/
def Dialogues.stack (E : Dialogues k S) (e : ℕ) :
    Stack (inner k) (fun d hd => (S d hd).driver e hd) where
  registers := registers
  slot := rfl
  mode _ _ hs := hs.1.1
  body := dispatch k (packed k E.body)
  A := 206 + (33*coefficient k E.A + 20)*coefficient k E.A + RAM.Window.directFactor (3+k)
  k := max 120 ((120+E.b)+(120+E.b))
  intervals := by
    intro d hd x f hf
    by_cases h : x.degree + 2 ≤ requestScale d
    · rw [(S d hd).step_small e hd x h]
      let r := Window.solve e x
      let t := 1 + RAM.Window.directFactor (3+k)*r.2^120 + 1
      refine ⟨4 + (200*(x.degree+2+d)^2 + t), ?_, ?_⟩
      · refine .charge _ (.done (n := 200*(x.degree+2+d)^2 + t) ?_)
        intro s hs _ tail
        apply enter x s hs tail (packed k E.body)
        rw [ite_eq_left h]
        exact finish_run x s hs tail e
      simp only [Query.localCost,Nat.add_zero]
      rw [show 4+(200*(x.degree+2+d)^2+t) = 200*(x.degree+2+d)^2+(t+4) by omega]
      exact payment x.degree d r.2 _ _ _ (t+4) (.inr (by unfold t; omega))
    have hs : 1 < x.degree := by have := degree_le_request d; omega
    obtain ⟨m,run,hm⟩ := E.pack e hd x hs (Nat.lt_of_not_ge h) f hf
    refine ⟨200*(x.degree+2+d)^2 + m, run.prepend
      (B' := dispatch k (packed k E.body)) rfl _ ?_, ?_⟩
    · intro s hs' _ tail t l hr
      apply enter x s hs' tail (packed k E.body)
      rw [ite_eq_right h]
      exact hr
    exact payment x.degree d _ _ _ _ m (.inl hm)

namespace Algorithm

variable (E : Algorithm k S) (e : ℕ)

/-- Generate the complete stack code by compiling the synchronous block. -/
def stack : Stack (inner k) (fun d hd => (S d hd).driver e hd) :=
  E.dialogues.stack e

theorem stack_program : (E.stack e).program = program k E.code := rfl

variable (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, (S d hd).Priced)

include correct priced in
theorem execute (d : ℕ) (hd : 5 ≤ d) :
    let K := E.stack e
    let t := K.k + 1 + 8*p.branch
    ∃ g : Graph.FirstPlans.Answers d, Valid g ∧ Block.Implements K.program (port (inner k) g)
      (fun x => EnumerationBudget ((K.A + 11) * 3^t) ((power p e + 1) * t)
        ((p.b + 1) * t) x.degree d) := by
  intro K t
  refine ⟨fun x => (((S d hd).driver e hd).solve x).answer,
    (S d hd).correct e hd (correct d hd), ?_⟩
  rintro x s _ ⟨hs, hw, rfl⟩
  have run := K.execute (fun d hd => (S d hd).correct e hd (correct d hd))
    (fun d hd => (S d hd).stack e hd (priced d hd)) d hd x s hs hw
  rw [Nat.zero_add] at run
  exact run.mono (EnumerationBudget.overhead (K.A + 11) t
    ((S d hd).cost e hd (priced d hd) x))

/-- The degree-independent service ready to link into the table caller. -/
def intersections (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, (S d hd).Priced) :
    Table.Intersections k :=
  let K := E.stack e
  let t := K.k + 1 + 8*p.branch
  { program := program k E.code
    C := (K.A + 11) * 3^t
    a := (power p e + 1) * t
    b := (p.b + 1) * t
    execute := E.execute e correct priced }

end Algorithm
end GI.Enumeration.Large
