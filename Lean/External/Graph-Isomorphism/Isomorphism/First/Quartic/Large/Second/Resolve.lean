module

public import Isomorphism.First.Quartic.Large.Second.Opening
public import Isomorphism.First.Quartic.Large.Second.Branch

@[expose] public section

/-!
# Replacing one short call by its complete resolver

The two local programs prepare and solve the top projection. The branch
tests the actual returned word. Its own charge pays for the request and
the projection work, so the enclosing program needs no independent bound
on the length of the short packet.
-/

noncomputable section

namespace GI.Quartic.Large.Whole

open GI.RAM GI.RAM.Formula
open GI.Faithful.Ordinary (Rules)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)
open GI.Graph.FirstPlans.Alternative.Promoted (held)

def localCode (k : ℕ) (top : Program) : Block :=
  .seq (.basic (.seq (opening k).choose top)) (branch k)

variable {k : ℕ} {c : Rules} {P : Projections c} (B : TopProgram k P)

theorem resolve_run (e : ℕ) (layers : Bound.Monomial) (hp : ∀ d hd, (P d hd).Correct) :
    ∃ A b : ℕ, ∀ {d : ℕ} (hd : 5 ≤ d) (x : Faithful.Input d)
      (j : First (Exact.parameters c e layers) x) (r : Request (Exact.parameters c e layers) j.val)
      (g : Replies (Exact.parameters c e layers) x)
      (_hg : ∀ y : Proposal (Exact.parameters c e layers) x, y.val.Good (g y)) (w : Bits),
      let q := dispatch (p := Exact.parameters c e layers) hd (P d hd) x j r
      ∃ m, Eval (channel k x g) (localCode k B.code)
        (held x.degree (ShortRead.Second.question j.val.measure r.val) w)
        (held x.degree (r.val.wireReply (q.run g)) w) (q.requests g) m ∧
        m ≤ A*(j.val.measure+2+d+q.localCost g+w.length+1)^b := by
  obtain ⟨f,hf,prepare⟩ := (opening k).choose_spec
  obtain ⟨u,hu,next⟩ := branch_run k
  have bound := (((Poly.const 2).add hf).add ((Poly.const B.A).mul (poly_pow B.b))).add hu
  obtain ⟨A,b,price⟩ := bound
  refine ⟨A,b,?_⟩
  intro d hd x j r g hg w q
  let N := j.val.measure+2+d+q.localCost g+w.length
  let h := projection_allowed j.val r
  let z := (P d hd).solve (localSize j.val r) r.val.topQuestion h
  have hm : z.2 + r.val.measure ≤ q.localCost g := dispatch_fee (p := Exact.parameters c e layers) hd (P d hd) x j r g
  have he : localSize j.val r + 2 + d + z.2 ≤ N := by unfold localSize N; omega
  have hr : r.val.measure ≤ N := by unfold N; omega
  have hw : w.length ≤ N := by unfold N; omega
  have l := prepare x.degree j.val.measure r.val w N (by unfold N; omega) hr
  have v := projection B hd x.degree (localSize j.val r) r.val h w
  have start := Eval.basic (C := channel k x g) (l.seq v) (fun a => extra_clean a _ _ _ _)
  have hz : r.val.topQuestion.Good z.1 := (P d hd).correct (hp d hd) h
  obtain ⟨m,run,hm'⟩ := next hd x j r z.1 g w N hz hg hr hw
  have pre := start.seq run
  rw [List.nil_append] at pre
  have hc := Nat.mul_le_mul_left B.A (Nat.pow_le_pow_left he B.b)
  have hrun : q.run g = (following hd x j r z.1).run g := by
    unfold q dispatch following
    rw [Query.reindex_run,Query.reindex_run]
    rfl
  have hlist : q.requests g = (following hd x j r z.1).requests g := by
    unfold q dispatch following
    rw [Query.reindex_requests,Query.reindex_requests]
    rfl
  rw [hrun,hlist]
  refine ⟨_,pre,?_⟩
  change 1 + (1 + f N + B.A*(localSize j.val r+2+d+z.2)^B.b) + m ≤ A*(N+1)^b
  have ht : 2+f N+B.A*N^B.b+u N ≤ A*(N+1)^b := price N
  omega

end GI.Quartic.Large.Whole
