module

public import GIE.Backend.Tables
public import GIE.Backend.Ports
public import GIE.Machine.Routine

@[expose] public section

/-! # Exact transporters and the cost of invoking the explicit program -/

noncomputable section
namespace GIE

open GI GI.LogSquared GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GI.FiniteAlgebra.Transport Machine

theorem Backend.question_size {t m : ℕ} {C : Cover (Fin m)} (q : Explicit.Request C) :
    Explicit.size t C q ≤ 16 + (Explicit.input t C q).length := by
  cases q <;> simp only [Explicit.size,Explicit.input,Explicit.Request.rows,
    Explicit.body,List.length_append,Codec.nat_length] <;> omega

variable {l k : ℕ} (S : Backend.Tables l)

theorem Backend.Tables.routine :
    Routine l (fun z : Backend.Question => z.d) (fun z => z.before)
      (fun z => Explicit.output z.C (S.solve z)) :=
  Routine.resize S.block (((Paid.const _ _ 16).add (.input _ _)).mono
    fun z => Backend.question_size z.q)

namespace Acting.Problem

variable {G : Type} [Group G] {v t : ℕ} {D : Acting G v t} {X : Set G}
    (b : D.Problem X)

def question : Backend.Question := ⟨⟨t,v,D.cover,b.request⟩, D.degree, D.quotientBound⟩

def result : Fiber X ((v+1)^2) where
  answer := D.receive (S.solve b.question)
  exact := D.receive_correct b.exact (S.correct b.question)
  short := fun _ => D.receive_small (q := b.request) (S.correct b.question)

theorem result_word :
    Solvable.reply D.embedding (b.result S).answer =
      Explicit.output D.cover (S.solve b.question) := by
  exact congrArg (Faithful.Payload.cosetCodec v).option.put (D.receive_number (S.solve b.question))

end Acting.Problem

theorem Backend.Tables.dispatch {ι : Type*} {G : ι → Type} [∀ i, Group (G i)]
    {v t : ι → ℕ} {D : ∀ i, Acting (G i) (v i) (t i)} {X : ∀ i, Set (G i)}
    (b : ∀ i, (D i).Problem (X i)) (h : k ≤ l) :
    Routine k t (fun i => (b i).question.before)
      (fun i => Solvable.reply (D i).embedding ((b i).result S).answer) :=
  ((S.routine.pull (fun i => (b i).question)).limit h).congr
    fun i => ((b i).result_word S).symm

end GIE
