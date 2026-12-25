module

public import GIReduce.Algebra.Finite.Cost.Permutation.Program

@[expose] public section

/-!
# List traversals with elementary operation charges
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {G X α β : Type*}

def collect (f : α → Plan G X β) : List α → Plan G X (List β)
  | [] => .done []
  | a::l => (f a).bind fun b => (collect f l).bind fun r => .done (b::r)

def gather (f : α → Plan G X (List β)) (l : List α) : Plan G X (List β) :=
  (collect f l).bind fun r => .done r.flatten

def select (f : α → Plan G X Bool) : List α → Plan G X (List α)
  | [] => .done []
  | a::l => (f a).bind fun b => (select f l).bind fun r => .done (if b then a::r else r)

def first (f : α → Plan G X (Option β)) : List α → Plan G X (Option β)
  | [] => .done none
  | a::l => (f a).bind fun b => match b with
    | none => first f l
    | some x => .done (some x)

def search (f : α → Plan G X Bool) (l : List α) : Plan G X (Option α) :=
  first (fun a => (f a).bind fun b => .done (if b then some a else none)) l

variable [Group G] [DecidableEq G] [DecidableEq X] {ρ : RightAction G X} {n : ℕ}

theorem collect_spec {f : α → Plan G X β} {h : α → β}
    (hf : ∀ a, Computes ρ (f a) (h a) n) (l : List α) :
    Computes ρ (collect f l) (l.map h) (l.length*n) := by
  induction l with
  | nil => exact Computes.ret _ _ _
  | cons a l ih =>
    rw [collect,List.map_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (hf a).bind (f := fun b => (collect f l).bind fun r => .done (b::r))
      (ih.thenRet (h a :: ·))

theorem gather_spec {f : α → Plan G X (List β)} {h : α → List β}
    (hf : ∀ a, Computes ρ (f a) (h a) n) (l : List α) :
    Computes ρ (gather f l) (l.flatMap h) (l.length*n) :=
  ((collect_spec hf l).thenRet List.flatten).replace (by rw [List.flatMap_def])

theorem select_spec {f : α → Plan G X Bool} {h : α → Bool}
    (hf : ∀ a, Computes ρ (f a) (h a) n) (l : List α) :
    Computes ρ (select f l) (l.filter h) (l.length*n) := by
  induction l with
  | nil => exact Computes.ret _ _ _
  | cons a l ih =>
    rw [select,List.filter_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (hf _).bind ?_
    exact ih.thenRet (fun r => if h a then a::r else r)

theorem first_spec {f : α → Plan G X (Option β)} {h : α → Option β}
    (hf : ∀ a, Computes ρ (f a) (h a) n) (l : List α) :
    Computes ρ (first f l) (l.findSome? h) (l.length*n) := by
  induction l with
  | nil => exact Computes.ret _ _ _
  | cons a l ih =>
    rw [first,List.findSome?_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (hf _).bind ?_
    cases h a
    · exact ih
    · exact Computes.ret _ _ _

theorem search_spec {f : α → Plan G X Bool} {h : α → Bool}
    (hf : ∀ a, Computes ρ (f a) (h a) n) (l : List α) :
    Computes ρ (search f l) (l.find? h) (l.length*n) := by
  refine (first_spec (fun a => (hf a).thenRet (fun b => if b then some a else none)) l).replace ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons,List.find?_cons]
    cases h a
    · exact ih
    · rfl

end GI.FiniteAlgebra.PermutationProgram
