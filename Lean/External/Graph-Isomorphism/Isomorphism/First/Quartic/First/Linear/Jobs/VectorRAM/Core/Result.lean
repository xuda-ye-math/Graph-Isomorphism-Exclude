module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Initial
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Compute

@[expose] public section

/-!
# Decoding the result of the walk

There is one tag and one payload. Its two possible meanings are a
list of cyclic lifts and a list of cut matrices. Neither branch needs
a second invocation with a different input convention.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

open GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)

theorem initializes : Initializes :=
  Initial.initializes Radical.computes

theorem of_round (advance : Round) : Program :=
  replay initializes advance

namespace Program

theorem which (walk : Program) (h : Ready Γ x) : Num Γ (fun i => bit (Divides (x i))) := by
  apply (walk h).headField.congr
  intro i
  dsimp only [Divides]
  cases hs : (x i).A.findCore with
  | inl s =>
    rw [code,field_zero,bit_false]
    rintro ⟨_,eq⟩
    cases eq
  | inr r => rw [code,field_zero,bit_true ⟨r,rfl⟩]

theorem cuts (walk : Program) (h : Ready Γ x) (r : ∀ i, (x i).A.Restriction) (hr : ∀ i, (x i).A.findCore = .inr (r i)) :
    Word Γ (fun i => Codec.nat.list.list.list.put (matrices (x i) (r i))) := by
  apply ((walk h).drop (Num.const Γ 2)).congr
  intro i
  rw [hr,code]
  rfl

theorem lifts (walk : Program) (h : Ready Γ x) (s : ∀ i, Result (x i)) (hs : ∀ i, (x i).A.findCore = .inl (s i)) :
    PermList Γ (fun i => generators (x i) (s i)) := by
  apply ((walk h).drop (Num.const Γ 1)).congr
  intro i
  dsimp only
  rw [hs,code]
  rfl

end Program

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

