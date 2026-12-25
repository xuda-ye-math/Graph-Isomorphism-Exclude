module

public import Isomorphism.First.Quartic.Large.Source
public import Isomorphism.First.Quartic.Large.Intervals
public import Isomorphism.First.Quartic.Large.Execute
public import Isomorphism.Quartic.Graph.Intersections
public import GIReduce.Bound.Quartic.Driver.Filter

@[expose] public section

/-!
# Stack program for the quartic faithful intersection algorithm

Only the register reserve and the synchronous structural block determine
the program. The large branch compiles its proposals and packs its saved
words. The small branch and the fallback both use the same fixed Luks
routine. The resulting service returns the compressed reply to the table
caller with all private storage and memory intact.
-/

noncomputable section

namespace GI.Quartic.Large

open GI.RAM GI.Graph.FirstPlans
open GI.Graph.FirstPlans.Alternative.Direct (inner registers payment)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (lower)

variable {k : ℕ} {p : Faithful.Parameters} {S : ∀ d, 5 ≤ d → Expansion p d}

/-- A finite program with no runtime degree, price exponent or
mathematical service supplied as an instruction. -/
def program (k : ℕ) (source : Block) : Program :=
  Driver.program registers (QuarticGuard.dispatch (QuarticDirect.finish k)
    (packed k (lower k source)))

/-- The local interval bound combines the two entry branches and pays
the logarithmic threshold test once per node. -/
def Dialogues.stack (E : Dialogues k S) (e : ℕ) :
    Stack (inner k) (fun d hd => (S d hd).driver e hd) where
  registers := registers
  slot := rfl
  mode _ _ hs := hs.1.1
  body := QuarticGuard.dispatch (QuarticDirect.finish k) (packed k E.body)
  A := 206 + (33*coefficient k E.A + 20)*coefficient k E.A + QuarticWindow.directFactor (3+k)
  k := max 120 ((120+E.b)+(120+E.b))
  intervals := by
    intro d hd x f hf
    by_cases h : x.degree + 2 ≤ requestScale d
    · rw [(S d hd).step_small e hd x h]
      let r := Window.solve e x
      let t := 1 + QuarticWindow.directFactor (3+k)*r.2^120 + 1
      refine ⟨4 + (200*(x.degree+2+d)^2 + t),
        QuarticDirect.small_intervals x k e (packed k E.body) f h,?_⟩
      simp only [Query.localCost,Nat.add_zero]
      rw [show 4+(200*(x.degree+2+d)^2+t) = 200*(x.degree+2+d)^2+(t+4) by omega]
      exact payment x.degree d r.2 _ _ _ (t+4) (.inr (by unfold t; omega))
    have hs : 1 < x.degree := by have := degree_le_request hd; omega
    obtain ⟨m,run,hm⟩ := E.pack e hd x hs (Nat.lt_of_not_ge h) f hf
    refine ⟨200*(x.degree+2+d)^2 + m,
      QuarticGuard.large_intervals x (QuarticDirect.finish k) _ f (Nat.lt_of_not_ge h) run,?_⟩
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
      (fun x => QuarticBudget ((K.A + 11) * 3^t) ((power p e + 1) * t)
        ((p.b + 1) * t) x.degree d) :=
  Large.execute (E.stack e) (fun d hd => (S d hd).correct e hd (correct d hd))
    (fun d hd => (S d hd).stepPrice e hd (priced d hd)) d hd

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
end GI.Quartic.Large
