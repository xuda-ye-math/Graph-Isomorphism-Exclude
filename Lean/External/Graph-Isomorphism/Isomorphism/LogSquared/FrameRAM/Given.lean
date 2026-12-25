module

public import Isomorphism.LogSquared.FrameRAM.Forward

@[expose] public section

/-! # Input and exact uncompressed reply of a solvable subproblem -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction

namespace Leaf
variable (s : Leaf)

attribute [local instance] dec

abbrev result : Option (GeneratorCoset s.K) := s.job.run.answer

theorem correct : answers s.result = s.wanted :=
  s.job.run.correct.trans ((s.question.task_exact (Coordinates.readBasis s.a.B.field)
    (Coordinates.readBasis s.question.basis)).trans s.exact_set)

structure Given (Γ : Formula.Context α) (b : α → Leaf) : Prop where
  node : Node.Data Γ (fun i => (b i).a)
  seeds : PermList Γ (fun i => (b i).gens.map (b i).act)
  target : Word Γ (fun i => (b i).a.put (b i).target)

variable {b : α → Leaf}

theorem Given.pull (h : Given Γ b) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Given Δ (b ∘ e) :=
  ⟨h.node.pull inc,h.seeds.weaken inc,h.target.weaken inc⟩

theorem Given.numbered (h : Given Γ b) :
    PermList Γ (fun i => (b i).job.N.gens.map (b i).job.act) := by
  apply Word.congr h.seeds
  intro i
  exact congrArg (fun ρ : (b i).K →* Perm (b i).a.degree =>
    (Codec.permutation _).list.put ((b i).gens.map ρ)) (b i).numbered.symm

theorem reply (h : LinearRAM.Input Γ (fun i => (b i).job)) :
    Word Γ (fun i => Solvable.reply (b i).act (b i).result) := by
  apply (LinearRAM.serves _ h).congr
  intro i
  unfold LinearRAM.Job.reply
  rw [(b i).numbered]
  rfl

end Leaf

end GI.LogSquared.FrameRAM
end
