module

public import GIReduce.Bound.Solvable.Suffix
public import GIReduce.Query.Bounds

@[expose] public section

/-!
# The membership dialogue for a prime-field coordinate

Record all suffix tests and one local unit for the generation of
each trial vector. At a successful pivot one more unit constructs
the remainder. The probe counts keep the actual suffix length as a
bound on the generator list in every membership request.
-/

namespace GI.Faithful.Layer.Suffix

variable {X K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Suffix X K V) (x : X) (l : List X)

abbrev Dialogue (X V A : Type*) := Query (fun _ : List X × V => Bool) A

def service (q : List X × V) := s.check q.1 q.2

def tryScalars (z : V) : List K → Dialogue X V K
  | [] => .done 0
  | b :: bs => .charge 1 (.ask (l,z - b • s.row x) fun h =>
    if h then .done b else tryScalars z bs)

theorem tryScalars_run (z : V) (bs : List K) : (s.tryScalars x l z bs).run s.service =
    (bs.find? fun b => s.check l (z - b • s.row x)).getD 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [tryScalars,Query.run,service,List.find?_cons]
    by_cases h : s.check l (z - b • s.row x) = true
    · simp [h,Query.run]
    · simpa [h] using ih

def limit (m : ℕ) (a : Dialogue X V K) (rows : ℕ) :=
  Query.Within (fun q => q.1.length) s.service a ⟨m,m,rows⟩

theorem limit_zero (a : K) (m n : ℕ) : s.limit m (.done a) n := by
  simp [limit,Query.Within,Query.localCost,Query.requests]

theorem limit_step {m n : ℕ} (q : List X × V) (h : q.1.length ≤ n)
    (k : Bool → Dialogue X V K) (hk : s.limit m (k (s.service q)) n) :
    s.limit (m+1) (.charge 1 (.ask q k)) n := by
  obtain ⟨hl,hc,hb⟩ := hk
  dsimp only at hl hc
  simp only [limit,Query.Within,Query.localCost,Query.requests,List.length_cons]
  exact ⟨by omega,by omega,fun r hr => (List.mem_cons.mp hr).elim
    (fun he => he.symm ▸ h) (hb r)⟩

theorem tryScalars_limit (z : V) (bs : List K) :
    s.limit bs.length (s.tryScalars x l z bs) l.length := by
  induction bs with
  | nil => exact s.limit_zero _ _ _
  | cons b bs ih =>
    rw [tryScalars,List.length_cons]
    apply s.limit_step _ le_rfl
    split
    · exact s.limit_zero _ _ _
    · exact ih

def choose (z : V) : Dialogue X V K :=
  .charge 1 (.ask (l,s.row x) fun h => if h then .done 0 else s.tryScalars x l z s.scalars)

theorem choose_run (z : V) : (s.choose x l z).run s.service = s.pivot x l z := by
  rw [choose,Query.run,Query.run,service,pivot]
  split
  · rfl
  exact s.tryScalars_run _ _ _ _

theorem choose_limit (z : V) :
    s.limit (s.scalars.length+1) (s.choose x l z) l.length := by
  rw [choose]
  apply s.limit_step _ le_rfl
  split
  · exact s.limit_zero _ _ _
  exact s.tryScalars_limit _ _ _ _

def dialogue : List X → ℕ → V → Dialogue X V K
  | [], _, _ => .done 0
  | x::xs, 0, z => s.choose x xs z
  | x::xs, i+1, z =>
    (s.choose x xs z).bind fun b => .charge 1 (dialogue xs i (z - b • s.row x))

theorem dialogue_run (i : ℕ) (z : V) :
    (s.dialogue l i z).run s.service = s.read l i z := by
  induction l generalizing i z with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => exact s.choose_run _ _ _
    | succ i => rw [dialogue,Query.run_bind,Query.run,choose_run,ih,read]

theorem dialogue_limit (i : ℕ) (z : V) :
    s.limit (l.length * (s.scalars.length+2)) (s.dialogue l i z) l.length := by
  induction l generalizing i z with
  | nil => exact s.limit_zero _ _ _
  | cons x xs ih =>
    obtain ⟨hl,hc,hb⟩ := s.choose_limit x xs z
    dsimp only at hl hc
    rw [List.length_cons,Nat.succ_mul]
    cases i with
    | zero =>
      refine ⟨?_,?_,fun q hq => Nat.le_succ_of_le (hb q hq)⟩
      · exact hl.trans (by dsimp only; omega)
      exact hc.trans (by dsimp only; omega)
    | succ i =>
      obtain ⟨hl',hc',hb'⟩ := ih i (z - s.pivot x xs z • s.row x)
      dsimp only at hl' hc'
      simp only [limit,Query.Within,dialogue,Query.localCost_bind,Query.requests_bind,
        Query.localCost,Query.requests,List.length_append,choose_run]
      exact ⟨by omega,by omega,fun q hq => Nat.le_succ_of_le
        ((List.mem_append.mp hq).elim (hb q) (hb' q))⟩

end GI.Faithful.Layer.Suffix
