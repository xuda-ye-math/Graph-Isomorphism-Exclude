module

public import GIMachine.First.Quartic.Projection.Cyclic.Width

@[expose] public section

/-!
# A linear bound on stored cosets

A pending goal already pays for the pair that will become the next
test. A returning answer already pays for its frame in the results
list. Thus moving a record between the active task and a suspended
batch cannot increase the total payload. Only a new comparison or
a merge can introduce fresh data.
-/

namespace GI.RAM.QuarticProjection.Cyclic.Space

open Listed

variable (M : Model)

def batchLoad (b : M.Batch) :=
  (M.goals b.todo).length + (M.results b.answers).length

def taskLoad : M.Task → ℕ
  | .test _ _ p => (M.coset p).length
  | .scan b => batchLoad M b
  | .value z => 2*(M.answer z).length + 1

def stackLoad : M.Stack → ℕ
  | [] => 0
  | (_,b)::s => batchLoad M b + stackLoad s

def load (x : M.State) := taskLoad M x.1 + stackLoad M x.2

variable (L : M.Leaf) {B : ℕ}

theorem start_load (n : ℕ) (I : M.SetOfSlots) (p : M.Pair) (hb : 2^M.q ≤ B) :
    taskLoad M (M.start L n I p) ≤ fresh M.n B := by
  cases n with
  | zero => exact answer_size M B (some p)
  | succ n =>
    rw [Model.start]
    split
    · exact answer_size M B _
    split
    · exact answer_size M B _
    exact spread_size M (M.half I) p hb

theorem return_load (b : M.Batch) (z : Option M.Pair) (s : M.Stack) (k : Bool) :
    load M (.scan (b.add z),s) = load M (.value z,(k,b)::s) := by
  simp only [load,taskLoad,stackLoad,batchLoad,Model.Batch.add,
    M.results_append,List.length_append,Driver.frame_length]
  omega

theorem move_load (x : M.State) (hb : 2^M.q ≤ B) :
    load M (M.move L x) ≤ load M x + fresh M.n B := by
  obtain ⟨t,s⟩ := x
  cases t with
  | test n I p =>
    have hs := start_load M L n I p hb
    change taskLoad M (M.start L n I p) + stackLoad M s ≤
      (M.coset p).length + stackLoad M s + _
    omega
  | scan b =>
    obtain ⟨n,I,J,l,a⟩ := b
    cases l with
    | nil =>
      have hs := answer_size M B (GeneratorCoset.merge a)
      change 2*(M.answer (M.shorten (GeneratorCoset.merge a))).length+1+stackLoad M s ≤
        batchLoad M ⟨n,I,J,[],a⟩ + stackLoad M s + _
      omega
    | cons p ps =>
      change (M.coset p).length + (batchLoad M ⟨n,I,J,ps,a⟩ + stackLoad M s) ≤
        batchLoad M ⟨n,I,J,p::ps,a⟩ + stackLoad M s + _
      simp only [batchLoad,M.goals_cons,List.length_append,Driver.frame_length]
      omega
  | value z =>
    cases s with
    | nil => exact Nat.le_add_right _ _
    | cons f s =>
      obtain ⟨k,b⟩ := f
      cases k with
      | false =>
        cases z <;> exact (return_load M b _ s false).le.trans (Nat.le_add_right _ _)
      | true =>
        cases z with
        | none => exact (return_load M b none s true).le.trans (Nat.le_add_right _ _)
        | some p =>
          change (M.coset p).length + (batchLoad M b + stackLoad M s) ≤
            2*(true :: M.coset p).length + 1 + (batchLoad M b + stackLoad M s) + _
          rw [List.length_cons]
          omega

theorem load_bound (p : M.Pair) (i : ℕ) (hb : 2^M.q ≤ B) :
    load M ((M.move L)^[i] (M.initial p)) ≤ (M.coset p).length + i*fresh M.n B := by
  induction i with
  | zero => rw [Nat.zero_mul]; exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul i,← Nat.add_assoc]
    exact (move_load M L _ hb).trans (Nat.add_le_add_right ih _)

end GI.RAM.QuarticProjection.Cyclic.Space
