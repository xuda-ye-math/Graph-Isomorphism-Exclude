module

public import Isomorphism.First.Quartic.Projection.Wide.Dispatch
public import Isomorphism.First.Quartic.Projection.Wide.Relations
public import Isomorphism.First.Quartic.Projection.Order

@[expose] public section

/-!
# A program for the unlisted projection

Testing the index uses the denominator of the first power quotient.
Its order test only needs the original cover and the capped packet.
The wide branch is called exactly when this second order test fails.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula First.Image

theorem tag_word : Word input tag := by
  have h : Word input (fun x => capped x.N x.t) := Word.input input ()
  obtain ⟨hb,hp⟩ := parse_capped (d := Job.d) (N := Job.N) (t := Job.t) h
  have p := (parse_project (d := Job.d) (N := Job.N) (t := Job.t) hp).2
  have hr := relations (Γ := input) (d := Job.d) (j := fun _ => 1) (J := fun x => x.t.J) p.degree p.lifts p.rels (Num.const input 1)
  have ht : Num input (fun x => bit (x.t.J.cyclicIndex ≤ projectedCap x.d x.N)) :=
    order_test (Γ := input) (d := Job.d) (B := fun x => projectedCap x.d x.N) (J := fun x => x.t.J.level 1) p.degree p.gens hr hb
  apply ((Word.iteEq ht (Num.const input 1) (Word.bit _ true) (Word.bit _ false)).append h).congr
  intro x
  simp only [tag,bit_eq]
  split
  · rw [decide_eq_true ‹_›]
    rfl
  · rw [decide_eq_false ‹_›]
    rfl

def unlisted {k i e : ℕ} {W : ∀ d, 5 ≤ d → WideQuotient d i}
    (P : PowersProgram k e) (L : WideProgram k W) :
    UnlistedProgram k (fun d hd => (W d hd).extend e) :=
  Classical.choice (assemble tag_word P L)

end GI.RAM.QuarticProjection.Wide
