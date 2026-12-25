module

public import Isomorphism.Controller.Frame
public import Isomorphism.Controller.Bounds
public import GIReduce.Graph.Controller.Charges

@[expose] public section

/-!
# Running a single candidate examination

Only a positive guard can reach the rooted solver. The caller accepts
any witness returned by that solver, inserts its whole component map,
and charges each filter to the minimum-peak reference comparison.
-/

namespace GI.Graph.Greedy

open RAM RAM.GraphControl Search

variable {n d A k : ℕ} {G H : SimpleGraph (Fin n)} {r t : Rows n}
  {ctx : Interface} {body : Block} {p : Matching G H} {a b : Fin n}

theorem leader_fit (hr : Presents r G) (lead : leader r a = true)
    {q : Request d} (fit : Fits (score r a + score r a) q) :
    WithinComparison G H q := by
  let c := Rooted.At G a
  let x : c := ⟨a,rfl⟩
  have eq : score r a = peak c.toSimpleGraph x := score_component hr c x
  rw [eq] at fit
  exact within_peak (.inl c) (x := x) (leader_min hr c x lead) fit

def trial (body : Block) : Block := .seq body (.basic commit)
def trialFee (A k n : ℕ) := 1 + A*(n+2)^k + commitFee n

theorem trial_run (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k)
    (hr : Presents r G) (ht : Presents t H) (ha : 0 < actualDegree r t)
    {f : StringSolver (internalDegree r t)} (hf : Compressed f)
    (hp : p.Viable) (ok : eligible r t p.fieldsOf a b = true) :
    ∃ q : Matching G H, q.Extends p ∧ q.Viable ∧ Excluded r q a b ∧
      ExecutesAt G H (ctx.port f) (trial body) (point ctx.degree r t a b p)
        (point ctx.degree r t a b q) (trialFee A k n) (grant r t a b) := by
  obtain ⟨lead,size,depth,free,unused⟩ := (eligible_iff p a b).mp ok
  obtain ⟨answer,work,qs,e,correct,count,width,price⟩ :=
    solver G H r t hr ht ha a b lead size depth ((Codec.nat.vector n).put p.fieldsOf) f hf
  have test : ExecutesAt G H (ctx.port f) body (point ctx.degree r t a b p)
      ((point ctx.degree r t a b p).set 0 (Rooted.wire answer)) (A*(n+2)^k) (grant r t a b) := by
    rw [grant_eq a b lead size]
    exact ⟨work,qs,e,price,count,fun q hq => leader_fit hr lead (width q hq)⟩
  cases answer with
  | none =>
    refine ⟨p,p.extends_refl,hp,fun _ _ _ => correct.mp rfl,?_⟩
    have no := commit_no (s := point ctx.degree r t a b p) (point_empty hd (by decide))
    exact (test.seq (.basic no.within)).mono (by unfold trialFee commitFee; omega) (by omega)
  | some u =>
    refine ⟨p.insert (assigned u) unused,Matching.insert_extends (assigned u) free unused,
      Matching.insert_viable hp unused,excluded_insert u unused,?_⟩
    exact (test.seq (.basic (point_commit hd u unused))).mono le_rfl (by omega)

def cell (body : Block) : Block := guarded mayCompare (trial body)
def cellFee (A k n : ℕ) := checkFee n + trialFee A k n + 5

theorem cell_run (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k)
    (hr : Presents r G) (ht : Presents t H) (ha : 0 < actualDegree r t)
    {f : StringSolver (internalDegree r t)} (hf : Compressed f)
    (hp : p.Viable) (a b : Fin n) :
    ∃ q : Matching G H, q.Extends p ∧ q.Viable ∧ Excluded r q a b ∧
      ExecutesAt G H (ctx.port f) (cell body) (point ctx.degree r t a b p)
        (point ctx.degree r t a b q) (cellFee A k n) (grant r t a b) := by
  have h₀ := point_empty (r := r) (t := t) (a := a) (b := b) (p := p) (i := 0) hd (by decide)
  have guard := point_spec (r := r) (t := t) (a := a) (b := b) (p := p) hd
  cases ok : eligible r t p.fieldsOf a b with
  | true =>
    obtain ⟨q,ext,hq,done,run⟩ := trial_run hd solver hr ht ha hf hp ok
    exact ⟨q,ext,hq,done,guarded_run h₀ guard (fun _ => run) (by simp [ok])⟩
  | false =>
    exact ⟨p,p.extends_refl,hp,excluded_skip hr ht ok,
      guarded_run h₀ guard (u := trialFee A k n) (by simp [ok]) (fun _ => rfl)⟩

end GI.Graph.Greedy
