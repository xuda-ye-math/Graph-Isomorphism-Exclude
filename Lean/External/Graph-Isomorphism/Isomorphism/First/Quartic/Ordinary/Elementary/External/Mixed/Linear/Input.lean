module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame
public import GIReduce.Algebra.Finite.Subspace.Effective

@[expose] public section

/-!
# Interface for ordered solvable subspace transport

A call uses the prime-field frame and the two lists of rows already
expanded by restriction of scalars. The frame includes the ordered
permutation base. No subspace transporter or computed answer occurs
among the inputs. The result is the exact generator coset, before
the final compression of the linear question.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.Faithful GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module

structure Job extends Solvable.Frame where
  request : GI.FiniteAlgebra.Dispatch.Rows N

namespace Job

variable (x : Job)

abbrev run := x.request.solve (GI.FiniteAlgebra.Dispatch.effective x.p x.P)

def reply := Solvable.reply x.act x.run.answer

end Job

variable {α β : Type} {Γ : Formula.Context α}

structure Input (Γ : Formula.Context α) (x : α → Job) : Prop
    extends Solvable.Data Γ (fun i => (x i).toFrame) where
  source : Word Γ (fun i => (x i).rows (x i).request.rs)
  target : Word Γ (fun i => (x i).rows (x i).request.ts)

namespace Input

variable {x : α → Job} (h : Input Γ x)
include h

theorem pull {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j z, Δ.val (r j) z = Γ.val j (e z)) :
    Input Δ (fun z => x (e z)) :=
  ⟨h.toData.pull e r he,h.source.pull e r he,h.target.pull e r he⟩

theorem reindex (e : β → α) : Input (Γ.reindex e) (fun z => x (e z)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : Input (Γ.bindFin n) (fun z => x z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Input

def Serves : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Job), Input Γ x →
    Word Γ (fun i => (x i).reply)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

