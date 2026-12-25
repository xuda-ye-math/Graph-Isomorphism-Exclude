module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Scalar.Equation
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Solver
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Shifting and shortening the scalar correction on the ordered cover
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Scalar

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Digit


section

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}

theorem shorten (v : ∀ i, Descent.View (M i) (u i)) (hn : Num Γ m)
    (z : ∀ i, (M i).Raw) (hw : Word Γ (fun i => Solvable.reply (u i) (z i))) :
    Word Γ (fun i => Solvable.reply (u i) (compress (M i) (z i)).data) := by
  obtain ⟨hl,hr⟩ := Solvable.parts u z hn hw
  apply Solvable.assemble
  · apply (Solvable.absent u z hw).congr
    intro i
    exact congrArg bit (propext (by simp [compress]))
  · apply Word.congr (hl.compressed hn)
    intro i
    dsimp only
    cases z i with
    | none => rfl
    | some b =>
      exact congrArg (Codec.permutation _).list.put <|
        Window.compress_map (u i) (v i).faithful (M i).domain.member_iff groupMember_spec b.generators
  apply Word.congr hr
  intro i
  dsimp only
  cases z i <;> rfl

end

namespace Visible

variable {α : Type} {Γ : Context α} {s : α → Line}
variable (h : Visible Γ s)
include h

theorem answer :
    Word Γ (fun i => Solvable.reply (s i).u ((s i).valid.answer (s i).hs)) := by
  have hw := Solvable.solver h.equation
  refine Solvable.shift (fun i => (s i).u) (fun i => (s i).G.subtype)
    (fun i => (s i).b.rep) (fun i => (s i).job.solve.answer) h.data.degree h.rep ?_
  apply hw.congr
  intro i
  change Solvable.reply (s i).frame.act (s i).job.solve.answer = _
  rw [(s i).act_eq]
  rfl

theorem recovered :
    Word Γ (fun i => Solvable.reply (s i).u
      (compress (s i).M ((s i).valid.answer (s i).hs)).data) :=
  shorten (fun i => (s i).v) h.data.degree (fun i => (s i).valid.answer (s i).hs) h.answer

end Visible
end GI.RAM.First.Quartic.Inflation.Affine.Scalar
