module

public import GIReduce.Auxiliary.SingleExponential.Replay.Accounting
public import GITheory.Auxiliary.SingleExponential.Recursion.Path

@[expose] public section

/-!
# Inherited storage bounds

Every edge of the actual ordered computation is a step in the quantitative
path relation. Extension degrees are included in the charged dimension.
A separate environment bound need only be checked when a restriction
changes the underlying problem.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Recursion.Contract

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    (D : Contract.{u,v} B read c)

def Along (c : ℕ) (x y : Node B read) : Prop :=
  ∃ i d b, Size.Path c x.size y.size i d b

theorem Along.refl (x : Node B read) : Along c x x :=
  ⟨1,0,1,Size.Path.refl _ _⟩

theorem Along.trans {x y z : Node B read} (h : Along c x y) (g : Along c y z) :
    Along c x z := by
  obtain ⟨_,_,_,p⟩ := h
  obtain ⟨_,_,_,q⟩ := g
  exact ⟨_,_,_,p.trans q⟩

theorem Along.bounds {x y : Node B read} (h : Along c x y) :
    (read y.p).degree ≤ (read x.p).degree ∧ (read y.p).M ≤ x.size.dimension c := by
  obtain ⟨_,_,_,p⟩ := h
  exact ⟨p.degree,p.bounds.2.2.1⟩

variable (x : Node B read)

theorem along_compare (s : Split x.frame ⊕ D.Normal x)
    {j : D.Job} (hj : j ∈ D.comparisons x s) :
    Along c x (Job.node D j) ∧ (Job.node D j).p = x.p := by
  cases s with
  | inl b =>
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    let : Finite (read x.p).G := (read x.p).D.finite
    have hm := Size.mass_lt b.proper
    exact ⟨⟨_,1,1,Size.Path.same rfl b.charge (by
      rw [Nat.add_comm]
      exact hm) Nat.one_pos (by rw [one_mul]; exact le_rfl)⟩,rfl⟩
  | inr h =>
    rw [comparisons] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨Along.refl _,rfl⟩
    generalize D.ruling x h = r at hj
    cases r with
    | empty | full => contradiction
    | proper l z hs _ _ =>
      obtain rfl := List.mem_singleton.mp hj
      have hi := x.frame.cut_size l z hs.le
      exact ⟨⟨1,0,1,Size.Path.cut hi ((zero_add _).le.trans hi.sub) le_rfl⟩,rfl⟩

theorem along_request (s : x.Instruction D.Normal c)
    {j : D.Job} (hj : j ∈ D.requests x s) : Along c x (Job.node D j) := by
  cases s with
  | terminal => contradiction
  | smaller y hn hi hd convert =>
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨1,0,1,Size.Path.cut hi ((zero_add _).le.trans hi.sub) hd.le⟩
  | family k calls count =>
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hj
    obtain ⟨y,hy⟩ := y
    cases k with
    | same b hb =>
      have hi : x.size.Inherited y.size := hy.1
      exact ⟨1,0,b,Size.Path.same hi.same
        (by rw [one_mul]; exact Nat.pow_le_pow_right (by decide) hi.cut)
        ((zero_add _).le.trans hi.sub) (by omega) hy.2⟩
    | fresh => exact ⟨1,0,1,Size.Path.fresh hy.1 hy.2⟩

def Preserves (n : P → ℕ) : Prop :=
  ∀ x h j, j ∈ D.requests x (D.restrict x h) → n (Job.node D j).p ≤ n x.p

theorem descend {n : P → ℕ} (hn : D.Preserves n)
    {j k : D.Job} (hk : k ∈ D.children j) :
    Along c (Job.node D j) (Job.node D k) ∧ n (Job.node D k).p ≤ n (Job.node D j).p := by
  cases j with
  | compare x =>
    obtain ⟨p,e⟩ := D.along_compare x _ hk
    exact ⟨p,(congrArg n e).le⟩
  | restrict x h => exact ⟨D.along_request x _ hk,hn x h k hk⟩

end GI.Auxiliary.SingleExponential.Recursion.Contract
