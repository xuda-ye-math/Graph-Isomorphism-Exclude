module

public import GIReduce.Auxiliary.SingleExponential.Recursion.Contract

@[expose] public section

/-!
# Exact transport from normalized restrictions

The first recursion contracts all smaller restrictions. The second
resumes the original problem only once, on the single surviving coset.
At a normalization split every child is visited, and the full collection
of successful translates is compressed before it is returned.
-/

namespace GI.Auxiliary.SingleExponential.Recursion

open Normalization GI.FiniteAlgebra.Transport GI.Position.BudgetTest

universe u

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}

namespace Node

variable (x : Node B read)

structure Tail (c : ℕ) where
  value : x.Answer
  receipt : Receipt
  bound : 4 * receipt.visits ≤ x.weight c

def resume (get : x.Service c) (r : x.Restriction) : x.Tail c := by
  cases r with
  | empty he => exact ⟨Instance.reject he, .empty, Nat.zero_le _⟩
  | full ha =>
    exact ⟨Instance.accept x.frame.l x.frame.top x.frame.short ha, .empty, Nat.zero_le _⟩
  | proper l z hs hz hc =>
    let y := x.change (x.frame.cut l z hs.le)
    have h : 4 * y.weight c ≤ x.weight c := x.frame.cut_cost c l z hs
    have hd : y.weight c < x.weight c := by
      have : 0 < y.weight c := y.size.positive_weight c
      omega
    let u := get y hd
    refine ⟨⟨u.value.answer,?_,u.value.short⟩, u.receipt,
      (Nat.mul_le_mul_left 4 u.bound).trans h⟩
    exact u.value.exact.trans (x.frame.cut_target l z hs.le hz hc)

def finish (get : x.Service c) (r : x.Finding c) : x.Report c :=
  let t := x.resume get r.value
  let current : Receipt := ⟨r.chain + 1, r.localCost, r.localCost,
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩
  ⟨t.value, (current.join r.probes).join t.receipt,
    x.size.siblings c r.probe_bound t.bound (Nat.add_le_add_right r.chain_bound _)⟩

def collected (b : Split x.frame)
    (get : ∀ y : {y // y ∈ b.expand}, y.val.Answer)
    (answers : List (Option (GeneratorCoset (read x.p).G)))
    (he : answers = b.expand.attach.map fun y => (get y).answer) : x.Answer := by
  let : Finite (read x.p).G := (read x.p).D.finite
  refine ⟨shorten (read x.p).D.test (GeneratorCoset.merge answers),?_,
    shorten_limit (read x.p).D.test (read x.p).D.correct _⟩
  rw [he]
  exact (x.frame.merge b.expand get b.union).exact

def split (get : x.Service c) (b : Split x.frame) : x.Report c := by
  let child := fun y : {y // y ∈ b.expand} =>
    get (x.change y.val) (b.smaller c y.property)
  let run : {y // y ∈ b.expand} → Option (GeneratorCoset (read x.p).G) × Receipt := fun y =>
    let r := child y
    (r.value.answer,r.receipt)
  let t := Receipt.collect run b.expand.attach
  have ht := Receipt.collect_eq run b.expand.attach
  have h : 4 * t.2.visits ≤ x.weight c := by
    unfold t
    rw [ht]
    change 4 * (Receipt.total (fun y => (run y).2) b.expand.attach).visits ≤ _
    rw [Receipt.total_visits]
    apply x.size.bounded_family c
    intro n hn
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hn
    rw [List.length_map, List.length_attach]
    exact (Nat.mul_le_mul_left _ (child y).bound).trans (b.pay c y.property)
  exact ⟨x.collected b (fun y => (child y).value) t.1 (congrArg Prod.fst ht),
    (Receipt.one 0).join t.2, x.size.siblings c (localVisits := 1) (probes := 0) (Nat.zero_le _) h (by omega)⟩

end Node

namespace Contract

variable (D : Contract B read c)

def find (x : Node B read) (h : D.Normal x) (get : x.Service c) : x.Finding c :=
  match D.restrict x h with
  | .terminal r => ⟨r, 1, 0, .empty, x.size.positive, Nat.zero_le _⟩
  | .smaller y hn hi hd convert =>
    let lt := x.size.contract c _ hi hd
    x.delegate y hi hd convert (find y hn fun z hz => get z (hz.trans lt))
  | .family k calls count => x.probe get k calls count
termination_by x.size.M
decreasing_by exact hd

def solve (x : Node B read) : x.Report c :=
  let get : x.Service c := fun y _ => solve y
  match D.inspect x with
  | .inl b => x.split get b
  | .inr h => x.finish get (D.find x h get)
termination_by x.weight c
decreasing_by assumption

theorem visits (x : Node B read) :
    (D.solve x).visits ≤
      2 ^ (2 + (Size.rate c C + 512 + C) * x.size.s) * x.size.M ^ Size.power c :=
  (D.solve x).bound.trans (x.size.cap c)

theorem charged (x : Node B read) :
    (D.solve x).receipt.charged ≤
      2 ^ (2 + (Size.rate c C + 512 + C) * x.size.s) * x.size.M ^ Size.power c *
        (D.solve x).receipt.peak :=
  (D.solve x).receipt.bound.trans (Nat.mul_le_mul_right _ (D.visits x))

theorem correct (x : Node B read) :
    answers (D.solve x).value.answer = x.frame.solutions :=
  (D.solve x).value.exact

theorem short (x : Node B read) : Short (D.solve x).value.answer :=
  (D.solve x).value.short

def root (p : P) (l : List (read p).G) (h : listGroup l = ⊤) : Node B read :=
  ⟨p,Frame.initial B _ l h⟩

variable (p : P) (l : List (read p).G) (h : listGroup l = ⊤)

theorem root_target : (root (B := B) p l h).frame.solutions = (read p).T := by
  exact Set.inter_eq_self_of_subset_left fun _ _ => Subgroup.mem_top _

def answer := (D.solve (root p l h)).value.answer

theorem answer_exact : answers (D.answer p l h) = (read p).T :=
  (D.correct (root p l h)).trans (root_target p l h)

theorem answer_short : Short (D.answer p l h) := D.short _

theorem root_visits : (D.solve (root p l h)).visits ≤
    2 ^ (2 + (Size.rate c C + 512 + C) * (read p).degree) * (read p).M ^ Size.power c :=
  D.visits _

end Contract

end GI.Auxiliary.SingleExponential.Recursion
