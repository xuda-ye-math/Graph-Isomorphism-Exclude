module

public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Visible

@[expose] public section

/-!
# Returning to the walk

After the listed traversal, shorten once more on the marked domain
and drop the diagonal partner. A failed upper comparison returns
the original failure tag. The projection preserves the order of all
retained generators.
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked.Request

open GI.Faithful Formula ShortRead

theorem assemble (run : Word ports (fun x => x.M.answer x.checked.answer)) :
    Word ports output := by
  have h := Cyclic.shorten (fun x : Request => x.M.action)
    (fun x => Wreath.square_injective _ x.M.inj)
    (fun x => Position.Equalizer.member x.M.R)
    (fun x => Position.Equalizer.member_spec x.M.R)
    (fun x => x.checked.answer)
    ((degree.add degree).add (degree.add degree)) run
  have result : Word ports Request.result := by
    apply (back_word Request.t Request.B Request.U Request.hu
      (fun x => x.M.shorten x.checked.answer) degree h).congr
    intro x
    rw [Request.result,trial_eq]
  exact (fields.2.2.2.iteTop result (Word.bit _ false)).congr Request.choose

open GI.Quartic.Inflation (capacity enough)

theorem intrinsic (k : ℕ) (w : Word ports output) :
    ∃ (p : Program) (A b : ℕ), ∀ (x : Request) (s : State), Clean k s →
      RunsTo p (s.set 0 x.input) (s.set 0 x.output) (A * (x.input.length+1)^b) := by
  obtain ⟨p,_,⟨A,b,price⟩,run⟩ := w.assign (fun _ => 0) (dst := 0) (base := 33+k)
    (by intros; omega) (by omega)
  refine ⟨p,A,b,?_⟩
  intro x s hc
  have step := run (s.set 0 x.input) x x.input.length
    (fun _ => State.set_here ..) (fun _ => le_rfl) (by rw [State.set_here])
    (fun j hj => (s.set_other (by omega : j ≠ 0) _).trans (hc j (.inr hj)))
  rw [State.set_set] at step
  exact step.mono (price _)

theorem compile (k i : ℕ) (w : Word ports output) : Nonempty (ListedProgram k i) := by
  obtain ⟨p,A,b,run⟩ := intrinsic k w
  refine ⟨⟨p,A,13*b,?_⟩⟩
  intro d hd N t h _ B U _ hu hw z hz s _ hc
  let x : Request := ⟨d,N,t,h.1.1.1.1,B,U,hu.le,hw,z⟩
  let C := capacity d i N
  have hl : x.input.length ≤ C^12 := payload_bound hd h B U z hz
  have hC : 16 ≤ C := enough i (t.min_measure.trans h.1.1.1.1)
  have h₁ : 1 ≤ C^12 := Nat.one_le_pow _ _ (by omega)
  refine (run x s hc).mono ?_
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (GI.Tables.Size.add ((by decide : 2 ≤ 16).trans hC) hl h₁) _)

end GI.RAM.QuarticProjection.Inflation.Marked.Request
