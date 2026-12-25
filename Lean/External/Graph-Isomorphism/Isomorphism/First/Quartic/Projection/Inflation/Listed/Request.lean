module

public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Wire
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Read
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Bounds

@[expose] public section

/-!
# An incoming pair at a listed interval

Read the optional paired answer from the last field. On failure the
inner formula receives the identity coset, whose membership proof is
independent of the upper comparison. The final bit then suppresses
the unneeded result.
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked

open GI.Faithful Formula First ShortRead Listed.Anchor GI.FiniteAlgebra.Transport

structure Request where
  d : ℕ
  N : ℕ
  t : TopQuestion d
  small : t.measure ≤ N
  B : Layer.Slice t.J
  U : Layer.Slice t.J
  hu : B.group ≤ U.group
  size : B.width U ≤ Layer.allowance d N
  z : t.AtSlice U

namespace Request

variable (x : Request)

def input := payload x.N x.t x.B x.U x.z

def ports : Context Request := ⟨Unit,fun _ => input⟩

abbrev A := accepted x.t x.B x.U x.hu

def arg := x.z.data.answer.getD ⟨[],1⟩

theorem inside : x.arg.solutions ⊆ x.A := by
  intro y hy
  unfold arg at hy
  cases he : x.z.data.answer with
  | none =>
    rw [he] at hy
    change y * (1 : x.t.Source × x.t.Source)⁻¹ ∈ listGroup [] at hy
    have h : y = 1 := by simpa [listGroup] using hy
    exact h.symm ▸ x.A.one_mem
  | some a =>
    rw [he] at hy
    have hm : y ∈ answers x.z.data.answer := he.symm ▸ hy
    exact ((x.z.exact y).mp hm).2.2

abbrev vertex := graph x.t x.B x.U x.hu x.arg x.inside

def trial :=
  letI := x.B.eqKernel x.U x.hu
  Layer.run (x.t.quotient x.B) (x.B.passage x.U x.hu) x.t.faithful x.t.faithful_injective
    (x.B.listing x.U x.hu) x.arg x.inside

def result := Pullback.reply (Wreath.square x.t.faithful) x.trial.answer

def output := Cyclic.pairs x.t (TopQuestion.AtSlice.step x.B x.hu x.z).data

private theorem trial_some (a : GeneratorCoset (x.t.Source × x.t.Source))
    (ha : a.solutions ⊆ x.A) (eq : x.arg = a) :
    letI := x.B.eqKernel x.U x.hu
    x.result = Pullback.reply (Wreath.square x.t.faithful)
      (Layer.run (x.t.quotient x.B) (x.B.passage x.U x.hu) x.t.faithful x.t.faithful_injective
        (x.B.listing x.U x.hu) a ha).answer := by
  subst a
  rfl

theorem choose :
    (if (Cyclic.pairs x.t x.z.data).headD false then x.result else [false]) = x.output := by
  let value := if (Cyclic.pairs x.t x.z.data).headD false then x.result else [false]
  change value = x.output
  unfold output TopQuestion.AtSlice.step
  split
  · rename_i he
    have hn : value = [false] := by
      unfold value
      rw [Cyclic.pairs,he]
      rfl
    exact hn
  · rename_i a he
    have eq : x.arg = a := by rw [arg,he]; rfl
    have hp : value = x.result := by
      unfold value
      rw [Cyclic.pairs,he]
      rfl
    exact hp.trans (x.trial_some a (eq ▸ x.inside) eq)

end Request
end GI.RAM.QuarticProjection.Inflation.Marked
