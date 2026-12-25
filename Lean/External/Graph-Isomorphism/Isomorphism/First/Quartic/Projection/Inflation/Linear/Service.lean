module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Bounds
public import GIMachine.First.Restrict.Single

@[expose] public section

/-!
# A bit bound for a solvable singleton service

The formula has a polynomial bound in the request length even without
a size promise on the original problem. A short coset on an inflation
job then gives the required uniform power of the capacity.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Faithful GI.Faithful.Layer GI.Tables ShortRead Formula
open GI.Quartic.Inflation (capacity enough)

structure SolvableCall where
  d : ℕ
  N : ℕ
  t : TopQuestion d
  B : Slice t.J
  U : Slice t.J
  hs : SolvableSection B.group U.group
  v : B.VectorLayer U
  j : Fin t.q
  a : GeneratorCoset (t.Source × t.Source)
  e : Site (t.quotient B) (B.passage U v.strict.le) j a
  hl : 2^a.generators.length ≤ Nat.card (t.Source × t.Source)

namespace SolvableCall

def input (x : SolvableCall) := request x.N x.t x.B x.U x.j x.a

def output (x : SolvableCall) := Pullback.reply (Wreath.square x.t.faithful)
  (x.t.leaves x.B x.U x.hs x.v x.j x.a x.e x.hl).data.answer

abbrev FormulaAnswer := Word (First.Restrict.single input) output

theorem intrinsic (h : FormulaAnswer) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (x : SolvableCall) (s : State), Clean k s →
      RunsTo (P k) (s.set 0 x.input) (s.set 0 x.output) (A*(x.input.length+1)^b) := by
  obtain ⟨P,A,b,hp⟩ := First.Restrict.single_program h
  refine ⟨fun k => P (k+3),A,b,?_⟩
  intro k x s hs
  exact hp (k+3) x s fun j hj => hs j (.inr (by omega))

theorem bound {i : ℕ} (x : SolvableCall) (hd : 5 ≤ x.d) (h : BeyondPowers i x.N x.t) :
    x.input.length+1 ≤ (capacity x.d i x.N)^11 := by
  have hC := enough (d := x.d) i (x.t.min_measure.trans h.1.1.1.1)
  exact Size.plus (by omega) (Affine.request_bound hd h x.B x.U x.j x.a x.hl)
    (Size.one (by omega : 1 ≤ capacity x.d i x.N))

def leaf (k i : ℕ) (ok : FormulaAnswer) : SolvableLeaf k i := Classical.choice (by
  obtain ⟨P,A,b,hp⟩ := intrinsic ok
  refine ⟨P k,A,11*b,?_⟩
  intro d hd N t h _ B U _ hs v j a e hl s _ hclean
  let x : SolvableCall := ⟨d,N,t,B,U,hs,v,j,a,e,hl⟩
  apply (hp k x s hclean).mono
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (x.bound hd h) _))

end SolvableCall
end GI.RAM.QuarticProjection.Inflation.Linear
