module

public import Isomorphism.First.Quartic.Large.Compile
public import Isomorphism.First.Alternative.Candidate.Expansion

@[expose] public section

/-!
# Framing the local dialogue

The raw entry and resume blocks use the private buffer above the caller's
registers. The existing buffer compiler moves this word to and from the
stack. Its quadratic overhead applies to the entire local run, including
all rejected proposals.
-/

noncomputable section

namespace GI.Quartic.Large

open GI.RAM GI.RAM.Driver
open GI.Graph.FirstPlans (wire)
open GI.Graph.FirstPlans.Alternative.Direct (inner registers)
open GI.Graph.FirstPlans.Alternative.Candidate (buffer clean packed_price)

def packed (k : ℕ) (B : Code) : Code :=
  (buffer k).compile (QuarticDirect.resolved k B)

def coefficient (k A : ℕ) : ℕ := 5 + (244 + QuarticWindow.directFactor (5+k))*A

variable {k d : ℕ} {p : Faithful.Parameters} {S : ∀ d, 5 ≤ d → Expansion p d}

/-- Every completed large expansion at the current degree produces
local stack intervals for the exact plan issued by the quartic driver. -/
theorem Dialogues.pack (E : Dialogues k S) (b : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hs : 1 < x.degree) (hp : requestScale d < x.degree+2) (f : Children x)
    (hf : ∀ y : Child x, y.val.Good (f y)) :
    let q := ((S d hd).driver b hd).step x
    let A := coefficient k E.A
    ∃ l, Intervals registers (packed k E.body) ((inner k).prepared d) (wire d)
        x f q (.start x.payload.encode) l ∧
      l ≤ (33*A+20)*A*(x.degree + 2 + d + q.localCost f)^((120+E.b)+(120+E.b)) := by
  let q := (S d hd).expand x hs hp
  let g : Replies p x := Query.induced (handle b hd x) f
  let N := x.degree + 2 + d + (q.substitute (handle b hd x)).localCost f
  have hN : 0 < N := by unfold N; omega
  have hx : x.degree+1 ≤ N := by unfold N; omega
  have hq : (q.substitute (handle b hd x)).localCost f ≤ N := Nat.le_add_left _ _
  have hc : q.localCost g ≤ (q.substitute (handle b hd x)).localCost f := by
    rw [Query.localCost_substitute]
    exact Nat.le_add_right _ _
  obtain ⟨n,localRun,hn⟩ := E.intervals d hd x hs hp g (induced_good b hd x f hf)
  have hn' : n ≤ E.A * N^E.b := hn.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hc _) _))
  obtain ⟨m,run,hm⟩ := localRun.compile b hd f hp hx hq (Prefix.start _ _ _ _)
  have hm' : m ≤ coefficient k E.A * N^(120+E.b) :=
    raw_price (C := 244 + QuarticWindow.directFactor (5+k)) hN hm hn'
  obtain ⟨l,intervals,price⟩ := run.compiled (fun s h => clean s h) m
    (fun _ _ _ => by simp [Entry.bytes])
  rw [(S d hd).step_large b hd x hs hp]
  exact ⟨l,intervals,price.trans (packed_price hN hm')⟩

end GI.Quartic.Large
