module

public import GIMachine.First.Quartic.Projection.Inflation.Linear.Sites
public import GIMachine.First.Quartic.Projection.Listed.Run
public import Isomorphism.SingleExponential.Projection.Linear.Leaf

@[expose] public section

/-!
# A uniform comparison on the original numbered pair domain

The outer permutation of a wreath element is unchanged by any
quotient of its base. Thus the comparison can use exactly the listed
interpreter's subset action. If the previous answer failed, an identity
coset is safe for the interpreter and the final tag discards its answer.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear

open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport ShortRead

open GI.RAM.QuarticProjection.Inflation.Linear (valid invoke invoke_eq)

structure Base (i : ℕ) where
  d : ℕ
  hd : 5 ≤ d
  N : ℕ
  t : TopQuestion d
  h : SmallIndex i N t
  he : t.J.cyclicLifts = []
  B : Slice t.J
  U : Slice t.J
  hb : t.J.cover.denominator ≤ B.group
  v : B.VectorLayer U
  z : t.AtSlice U
  hz : ShortAt z

structure Job (i : ℕ) extends Base i where
  rate : ℕ
  leaf : AtOne (t.quotient B) (B.passage U v.strict.le) rate

namespace Job

variable {i : ℕ} (x : Job i)

abbrev degree := x.d

abbrev budget := GI.SingleExponential.Inflation.capacity x.d i x.N

abbrev M : Listed.Model :=
  letI := x.t.J.eqDenote
  letI := x.t.J.enumeration
  { S := x.t.Source
    H := x.t.J.cover.denote
    Y := x.t.Space
    source := inferInstance
    base := inferInstance
    eqS := inferInstance
    eqY := inferInstance
    finite := inferInstance
    q := x.t.q
    n := x.t.points
    w := x.t.target
    u := x.t.faithful
    inj := x.t.faithful_injective
    R := x.t.anchors }

abbrev P := valid x.M (x.t.quotient x.B) (x.B.passage x.U x.v.strict.le)

def L : x.M.Leaf := invoke x.M x.leaf

def arg : x.M.Pair := x.z.data.answer.getD ⟨[],1⟩

def input := payload x.N x.t x.B x.U x.z

def output := Cyclic.pairs x.t (Inflated.linear x.v.strict.le x.z x.leaf).data

def state (m : ℕ) := (x.M.move x.L)^[m] (x.M.initial x.arg)

def block (s : x.M.State) := Driver.frame x.input ++ x.M.encode s

def word (m : ℕ) := x.block (x.state m)

def count := 5 * 2^(6*x.t.q)

def result := x.M.answer (x.M.shorten (x.M.custom x.L x.arg).answer)

theorem inside : x.arg.solutions ⊆ matched (x.t.quotient x.B) (x.B.passage x.U x.v.strict.le) := by
  intro y hy
  unfold arg at hy
  cases he : x.z.data.answer with
  | none =>
    rw [he] at hy
    change y * (1 : x.t.Source × x.t.Source)⁻¹ ∈ listGroup [] at hy
    have h : y = 1 := by simpa [listGroup] using hy
    exact h.symm ▸ (matched _ _).one_mem
  | some a =>
    rw [he] at hy
    have hm : y ∈ answers x.z.data.answer := he.symm ▸ hy
    exact ((x.z.exact y).mp hm).2.2

theorem replay :
    x.M.Safe x.L x.P x.M.q Finset.univ x.arg ∧
      (x.M.custom x.L x.arg).visits ≤ 2^(6*x.t.q) ∧
      (fixedRun x.t.pairDomain x.leaf x.arg x.inside).data.answer =
        x.M.shorten (x.M.custom x.L x.arg).answer :=
  GI.RAM.QuarticProjection.Inflation.Linear.run x.M x.leaf rfl x.t.pairDomain.member x.t.pairDomain.member_iff
    x.t.positive x.arg x.inside

theorem accepts (m : ℕ) : x.M.Valid x.P (x.state m) :=
  x.M.valid_steps x.L x.P x.arg x.replay.1 m

theorem last : x.state x.count = (.value (x.M.custom x.L x.arg).answer,[]) :=
  x.M.run_steps x.L x.arg x.count (Nat.mul_le_mul_left _ x.replay.2.1)

theorem next (m : ℕ) : x.state (m+1) = x.M.move x.L (x.state m) :=
  Function.iterate_succ_apply' _ _ _

theorem reply (j : Fin x.M.q) (p : x.M.Pair) (h : x.P j p) :
    x.M.answer (x.L j p) = Pullback.reply (Wreath.square x.t.faithful)
      (x.leaf j p h.1 h.2).data.answer := by
  exact congrArg x.M.answer (invoke_eq x.M x.leaf j p h)

private theorem found (a : x.M.Pair) (ha : a.solutions ⊆
    matched (x.t.quotient x.B) (x.B.passage x.U x.v.strict.le)) (he : x.arg = a) :
    x.result = Pullback.reply (Wreath.square x.t.faithful)
      (fixedRun x.t.pairDomain x.leaf a ha).data.answer := by
  subst a
  rw [result,← x.replay.2.2]
  rfl

theorem select :
    (if (Cyclic.pairs x.t x.z.data).headD false then x.result else [false]) = x.output := by
  let choice := if (Cyclic.pairs x.t x.z.data).headD false then x.result else [false]
  change choice = x.output
  unfold output Inflated.linear
  split
  · rename_i he
    have hv : choice = [false] := by
      unfold choice
      rw [Cyclic.pairs,he]
      rfl
    exact hv
  · rename_i a he
    have h : x.arg = a := by rw [arg,he]; rfl
    have hv : choice = x.result := by
      unfold choice
      rw [Cyclic.pairs,he]
      rfl
    exact hv.trans (x.found a (h ▸ x.inside) h)

end Job
end GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear
