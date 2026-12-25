module

public import Isomorphism.First.Enumeration.Large.Compile

@[expose] public section

/-!
# Compiling the synchronous two-pass source

The source channel exposes the full ordered candidate list. Lowering the
synchronous block and then packing the stack are polynomial in the measured
local cost, including the intervals used to resolve direct questions.
-/

noncomputable section

namespace GI.Enumeration.Large

open GI.RAM GI.RAM.Driver
open GI.Graph.FirstPlans (wire)
open GI.Graph.FirstPlans.Alternative.Direct (inner registers)
open GI.Graph.FirstPlans.Alternative.Candidate (buffer clean packed_price coefficient
  resolved raw_price Prefix)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval live lower factor start price)
open GI.Quartic (Replies Proposal Child Children)
open GI.Quartic.Large (channel dialogue Dialogue)

structure Dialogues (k : ℕ) {p : Faithful.Parameters}
    (S : ∀ d, 5 ≤ d → Expansion p d) where
  body : Code
  A : ℕ
  b : ℕ
  intervals : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d)
      (hs : 1 < x.degree) (hp : requestScale d < x.degree + 2) (g : Replies p x),
    (∀ y : Proposal p x, y.val.Good (g y)) →
    let q := (S d hd).expand x hs hp
    ∃ n, Dialogue k body x g q (.start x.payload.encode) n ∧
      n ≤ A * (x.degree + 2 + d + q.localCost g)^b


variable {k d : ℕ} {p : Faithful.Parameters}

/-- Only the synchronous structural block is supplied. A source call
has unit cost and need not run the child or test its degree. -/
structure Algorithm (k : ℕ) {p : Faithful.Parameters}
    (S : ∀ d, 5 ≤ d → Expansion p d) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree)
      (hp : requestScale d < x.degree + 2) (g : Replies p x),
    (∀ y : Proposal p x, y.val.Good (g y)) →
    let q := (S d hd).expand x hs hp
    ∃ n, Eval (channel k x g) code (live x.degree x.payload.encode)
      (live x.degree (x.encodeReply (q.run g))) (q.requests g) n ∧
      n ≤ A * (x.degree + 2 + d + q.localCost g)^b

variable {S : ∀ d, 5 ≤ d → Expansion p d}

/-- The generated suspension code increases the exponent by one. -/
def Algorithm.dialogues (E : Algorithm k S) : Dialogues k S where
  body := lower k E.code
  A := factor E.code * E.A + 20*(E.A+1)
  b := E.b+1
  intervals := by
    intro d hd x hs hp g hg
    let q := (S d hd).expand x hs hp
    let B := GI.Graph.FirstPlans.Alternative.Candidate.Source.compile
      (buffer k).saved (buffer k).temp E.code
    obtain ⟨n,he,hn⟩ := E.run d hd x hs hp g hg
    obtain ⟨m,run,bound⟩ := dialogue (g := g) q (start B x) he.path
    exact ⟨m,run,bound.trans (price _ (by omega) he.length_le hn)⟩


def packed (k : ℕ) (B : Code) : Code :=
  (buffer k).compile (resolved k B)

/-- Every completed large expansion at the current degree produces
local stack intervals for the exact plan issued by the enumeration driver. -/
theorem Dialogues.pack (E : Dialogues k S) (b : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hs : 1 < x.degree) (hp : requestScale d < x.degree+2) (f : Children x)
    (hf : ∀ y : Child x, y.val.Good (f y)) :
    let q := ((S d hd).driver b hd).step x
    let A := coefficient k E.A
    ∃ l, Intervals registers (packed k E.body) ((inner k).prepared d) (wire d)
        x f q (.start x.payload.encode) l ∧
      l ≤ (33*A+20)*A*(x.degree + 2 + d + q.localCost f)^((120+E.b)+(120+E.b)) := by
  let q := (S d hd).expand x hs hp
  let g : Replies p x := Query.induced (handle b x) f
  let N := x.degree + 2 + d + (q.substitute (handle b x)).localCost f
  have hN : 0 < N := by unfold N; omega
  have hx : x.degree+1 ≤ N := by unfold N; omega
  have hq : (q.substitute (handle b x)).localCost f ≤ N := Nat.le_add_left _ _
  have hc : q.localCost g ≤ (q.substitute (handle b x)).localCost f := by
    rw [Query.localCost_substitute]
    exact Nat.le_add_right _ _
  obtain ⟨n,localRun,hn⟩ := E.intervals d hd x hs hp g (induced_good b x f hf)
  have hn' : n ≤ E.A * N^E.b := hn.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hc _) _))
  obtain ⟨m,run,hm⟩ := compile b f localRun hs hp hx hq (Prefix.start _ _ _ _)
  have hm' : m ≤ coefficient k E.A * N^(120+E.b) :=
    raw_price k hN hm hn'
  obtain ⟨l,intervals,price⟩ := run.compiled (fun s h => clean s h) m
    (fun _ _ _ => by simp [Entry.bytes])
  rw [(S d hd).step_large b hd x hs hp]
  exact ⟨l,intervals,price.trans (packed_price hN hm')⟩

end GI.Enumeration.Large
