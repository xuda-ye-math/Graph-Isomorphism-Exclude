module

public import GIMachine.First.Quartic.Projection.Listed.Forward

@[expose] public section

/-!
# Time and result of the equalizer interpreter

Charge five steps per visited problem. Three of these pay for the
pending frame and the moves between alternatives. The unused steps
at the root leave the final answer untouched. Each external request
is covered by the supplied precondition on reachable comparisons.
-/

namespace GI.RAM.QuarticProjection.Listed.Model

open GI.Position GI.Position.Equalizer

variable {M : Model} {L : M.Leaf} {P : M.Accept}

def Steps (L : M.Leaf) (P : M.Accept) (x y : M.State) (n : ℕ) :=
  (M.move L)^[n] x = y ∧ ∀ i, i < n → M.Valid P ((M.move L)^[i] x)

theorem Steps.one {x : M.State} (h : M.Valid P x) : Steps L P x (M.move L x) 1 := by
  refine ⟨rfl,fun i hi => ?_⟩
  have : i = 0 := by omega
  exact this.symm ▸ h

theorem Steps.internal {x : M.State} (h : M.request x = none) :
    Steps L P x (M.move L x) 1 := by
  apply Steps.one
  intro i p he
  rw [h] at he
  contradiction

theorem Steps.seq {x y z : M.State} {m n : ℕ} (a : Steps L P x y m) (b : Steps L P y z n) :
    Steps L P x z (m+n) := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,a.1,b.1]
  intro i hi
  by_cases h : i < m
  · exact a.2 i h
  rw [← Nat.sub_add_cancel (by omega : m ≤ i),Function.iterate_add_apply,a.1]
  exact b.2 _ (by omega)

variable (M) (L : M.Leaf) (P : M.Accept)

def Tested (n : ℕ) : Prop :=
  ∀ (I : M.SetOfSlots) (p : M.Pair) (s : M.Stack), M.Safe L P n I p →
    let r := M.call L n I p
    ∃ m, Steps L P (.test n I p,s) (.value r.answer,s) m ∧ m + 3 ≤ 5*r.visits

def compare (n : ℕ) (I J : M.SetOfSlots) (p : M.Pair) :=
  thenSolve (M.call L n I p) (M.call L n J)

def Allowed (n : ℕ) (I J : M.SetOfSlots) (p : M.Pair) :=
  M.Safe L P n I p ∧ ∀ c, (M.call L n I p).answer = some c → M.Safe L P n J c

variable {M L P} {n : ℕ}

theorem compare_steps (ih : M.Tested L P n) (I J : M.SetOfSlots) (p : M.Pair)
    (l : List M.Pair) (a : List (Option M.Pair)) (s : M.Stack) (hp : M.Allowed L P n I J p) :
    let r := M.compare L n I J p
    ∃ m, Steps L P (.scan ⟨n,I,J,p::l,a⟩,s)
      (.scan ⟨n,I,J,l,a++[r.answer]⟩,s) m ∧ m ≤ 5*r.visits := by
  let b : M.Batch := ⟨n,I,J,l,a⟩
  obtain ⟨m,h,hc⟩ := ih I p ((true,b)::s) hp.1
  have start : Steps L P (.scan ⟨n,I,J,p::l,a⟩,s) (.test n I p,(true,b)::s) 1 :=
    Steps.internal rfl
  dsimp only [compare,thenSolve]
  cases he : (M.call L n I p).answer with
  | none =>
    rw [he] at h
    refine ⟨_,(start.seq h).seq (Steps.internal rfl),?_⟩
    change 1+m+1 ≤ 5*(M.call L n I p).visits
    omega
  | some v =>
    rw [he] at h
    obtain ⟨u,k,hk⟩ := ih J v ((false,b)::s) (hp.2 v he)
    have turn : Steps L P (.value (some v),(true,b)::s) (.test n J v,(false,b)::s) 1 :=
      Steps.internal rfl
    have done : Steps L P (.value (M.call L n J v).answer,(false,b)::s)
        (.scan (b.add (M.call L n J v).answer),s) 1 := by
      cases (M.call L n J v).answer <;> exact Steps.internal rfl
    refine ⟨_,((((start.seq h).seq turn).seq k).seq done),?_⟩
    change 1+m+1+u+1 ≤ 5*((M.call L n I p).visits+(M.call L n J v).visits)
    omega

theorem scan_steps (ih : M.Tested L P n) (I J : M.SetOfSlots) (l : List M.Pair)
    (a : List (Option M.Pair)) (s : M.Stack)
    (hl : ∀ p ∈ l, M.Allowed L P n I J p) :
    let rs := l.map (M.compare L n I J)
    ∃ m, Steps L P (.scan ⟨n,I,J,l,a⟩,s) (.value (M.merge (a++rs.map Report.answer)),s) m ∧
      m ≤ 1 + 5*(rs.map Report.visits).sum := by
  induction l generalizing a with
  | nil =>
    simp only [List.map_nil,List.append_nil,List.sum_nil,Nat.mul_zero,Nat.add_zero]
    exact ⟨1,Steps.internal rfl,le_rfl⟩
  | cons p l k =>
    obtain ⟨m,h,hm⟩ := compare_steps ih I J p l a s (hl _ List.mem_cons_self)
    obtain ⟨u,g,hu⟩ := k (a++[(M.compare L n I J p).answer])
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    rw [List.append_assoc,List.singleton_append] at g
    simp only [List.map_cons,List.sum_cons]
    exact ⟨m+u,h.seq g,by omega⟩

theorem tested (M : Model) (L : M.Leaf) (P : M.Accept) (n : ℕ) : M.Tested L P n := by
  induction n with
  | zero =>
    intro I p s _
    exact ⟨1,Steps.internal rfl,by change 4 ≤ 5; decide⟩
  | succ n ih =>
    intro I p s hp
    have start : Steps L P (.test (n+1) I p,s) (M.start L (n+1) I p,s) 1 :=
      Steps.one (M.valid_test P L s hp)
    dsimp only [Model.call,customCompute,customStep]
    rw [Model.start] at start
    by_cases h₀ : I.card = 0
    · simp only [h₀,ite_true] at start ⊢
      exact ⟨1,start,by change 4 ≤ 5; decide⟩
    simp only [h₀,ite_false] at start ⊢
    by_cases h₁ : I.card = 1
    · simp only [h₁,dite_true] at start ⊢
      exact ⟨1,start,by change 4 ≤ 5; decide⟩
    simp only [h₁,dite_false] at start ⊢
    rw [Safe,ite_eq_right h₀,dite_eq_right h₁] at hp
    let J := M.half I
    let l := M.spread J (M.compact p)
    obtain ⟨m,h,hm⟩ := scan_steps ih J (I \ J) l [] s hp
    refine ⟨1+m,start.seq h,?_⟩
    change 1+m+3 ≤ 5*(1+((l.map (M.compare L n J (I \ J))).map Report.visits).sum)
    omega

theorem run_steps (M : Model) (L : M.Leaf) (p : M.Pair) (n : ℕ)
    (hn : 5*(M.custom L p).visits ≤ n) :
    (M.move L)^[n] (M.initial p) = (.value (M.custom L p).answer,[]) := by
  obtain ⟨m,⟨h,_⟩,hm⟩ := M.tested L _ M.q Finset.univ p [] (M.safe_all L _ _ _)
  change m + 3 ≤ 5*(M.custom L p).visits at hm
  change (M.move L)^[m] (M.initial p) = (.value (M.custom L p).answer,[]) at h
  rw [← Nat.sub_add_cancel (by omega : m ≤ n),Function.iterate_add_apply,h]
  exact Function.iterate_fixed (M.finish_stable L _) _

theorem valid_steps (M : Model) (L : M.Leaf) (P : M.Accept) (p : M.Pair)
    (hp : M.Safe L P M.q Finset.univ p) (n : ℕ) :
    M.Valid P ((M.move L)^[n] (M.initial p)) := by
  obtain ⟨m,⟨h,v⟩,_⟩ := M.tested L P M.q Finset.univ p [] hp
  by_cases hn : n < m
  · exact v n hn
  change (M.move L)^[m] (M.initial p) = (.value (M.custom L p).answer,[]) at h
  rw [← Nat.sub_add_cancel (by omega : m ≤ n),Function.iterate_add_apply,h,
    Function.iterate_fixed (M.finish_stable L _)]
  intro i b he
  contradiction

end GI.RAM.QuarticProjection.Listed.Model
