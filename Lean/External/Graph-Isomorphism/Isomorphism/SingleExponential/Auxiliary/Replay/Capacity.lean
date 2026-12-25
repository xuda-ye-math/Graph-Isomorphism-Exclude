module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Encoding
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# A single packet allowance for the whole replay

The original problem packet, retained forest and normal form have local
polynomial bounds. The frame translate, reply, tags and wrappers are paid
here. Only degree reductions may increase the charged dimension. Their
geometric allowance is computed once at the root.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c}

def volume (q : Instance) (env : ℕ) := q.degree + q.M + env + 2

def capacity (c : ℕ) (q : Instance) (env : ℕ) :=
  q.degree + (2 ^ q.degree) ^ (4*c) * q.M + env + 2

def width (k n : ℕ) := n + 6 * n ^ k + n ^ 7 + 5

structure Compact (E : Encoding D) (env : P → ℕ) (k : ℕ) : Prop where
  preserves : D.Preserves env
  data : ∀ p, (E.data p).length ≤ volume (read p) (env p) ^ k
  forest : ∀ x : Node B read,
    (E.forest x.p x.frame.forest).length ≤ volume (read x.p) (env x.p) ^ k
  normal : ∀ x h, (E.normal x h).length ≤ volume (read x.p) (env x.p) ^ k

variable {n k : ℕ} {env : P → ℕ} {E : Encoding D} (x : Node B read)

theorem translate_size (hn : 2 ≤ n) (hs : (read x.p).degree + 1 ≤ n) :
    (translate x).length ≤ n ^ 7 := by
  apply reply_size _ _ hn hs
  rintro b h
  cases Option.some.inj h
  exact x.frame.short

theorem verdict_size (hn : 2 ≤ n) (hs : (read x.p).degree + 1 ≤ n) (r : x.Restriction) :
    (verdict x r).length ≤ n ^ 7 + 2 := by
  cases r with
  | empty => exact Nat.le_add_left 2 _
  | full =>
    rw [verdict,List.length_append,Codec.nat_length]
    have := translate_size x hn hs
    omega
  | proper l z lt _ _ =>
    rw [verdict,List.length_append,Codec.nat_length]
    have := translate_size (x.change (x.frame.cut l z lt.le)) hn hs
    omega

namespace Compact

variable (h : Compact E env k)
include h

theorem frame (bound : volume (read x.p) (env x.p) ≤ n) :
    (E.frame x).length ≤ n + 4 * n ^ k + n ^ 7 + 2 := by
  have hm := Nat.pow_le_pow_left bound k
  have hd := (h.data x.p).trans hm
  have hf := (h.forest x).trans hm
  unfold volume at bound
  have ht := translate_size x (n := n) (by omega) (by omega)
  simp only [Encoding.frame,Encoding.header,Replay.wrap,List.length_append,Codec.nat_length]
  omega

theorem packets (j : D.Job)
    (bound : volume (read (Contract.Job.node D j).p) (env (Contract.Job.node D j).p) ≤ n) :
    (E.input j).length ≤ width k n ∧ (output D j).length ≤ width k n := by
  cases j with
  | compare x =>
    have hi := h.frame x bound
    change volume (read x.p) (env x.p) ≤ n at bound
    unfold volume at bound
    have ho := reply_size (read x.p) (action _) (n := n) (by omega) (by omega)
      (D.result x) (D.short x)
    simp only [Encoding.input,output,List.length_append,Codec.nat_length,width]
    constructor <;> omega
  | restrict x a =>
    have hi := h.frame x bound
    change volume (read x.p) (env x.p) ≤ n at bound
    have hx := (h.normal x a).trans (Nat.pow_le_pow_left bound k)
    unfold volume at bound
    have ho := verdict_size x (n := n) (by omega) (by omega) (D.ruling x a)
    simp only [Encoding.input,Encoding.problem,output,List.length_append,
      Replay.wrap,Codec.nat_length,width]
    constructor <;> omega

theorem path {j : D.Job} (v : E.machine.Visit (.compare x) j) :
    Contract.Along c x (Contract.Job.node D j) ∧
      env (Contract.Job.node D j).p ≤ env x.p := by
  induction v with
  | root => exact ⟨.refl _,le_rfl⟩
  | child _ hy ih =>
    obtain ⟨step,mono⟩ := D.descend h.preserves hy
    exact ⟨ih.1.trans step,mono.trans ih.2⟩

theorem fits :
    E.machine.Fits (.compare x) (width k (capacity c (read x.p) (env x.p))) := by
  intro j v
  obtain ⟨p,he⟩ := h.path x v
  obtain ⟨hs,hm⟩ := p.bounds
  apply h.packets j
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hs ?_) he) _
  rw [← pow_mul, Nat.mul_comm (read x.p).degree, Nat.mul_comm 4 c, Nat.mul_assoc]
  exact hm

end Compact
end GI.RAM.Auxiliary.SingleExponential.Adaptive
