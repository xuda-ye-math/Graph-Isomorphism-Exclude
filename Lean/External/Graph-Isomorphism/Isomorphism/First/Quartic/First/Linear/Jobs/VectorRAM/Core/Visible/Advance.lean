module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Position
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Central

@[expose] public section

/-!
# A strict extension and its recalculated center
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)
open scoped IsMulCommutative

namespace Visible

theorem inner (q : Jobs.Transport.Query) (s : Core.State q) (one : s.OneType)
    (r : q.A.CoreRadical s.E) (he : ¬ s.check r 0) :
    let L := (s.advance r one he).val.E
    ∀ z ∈ L, Nat.card (Set.range fun y : L => y.val⁻¹*z*y.val) ≤ q.u^2 := by
  have hg := derived_growth s.stage r.info q.A.kernel_size (s.check r) (s.check_iff r)
    (Bool.eq_false_iff.mpr he)
  exact s.inner_bound one _ hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2

end Visible

namespace Ready

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

variable (input : Ready Γ x) (s : ∀ i, Core.State (x i)) (known : Recorded Γ x s)
    (one : ∀ i, (s i).OneType)
    (r : ∀ i, (x i).A.CoreRadical (s i).E)
    (hr : Word Γ (fun i => listWord (x i) (r i).rows.gens))

include input known one hr in
theorem advance (he : ∀ i, ¬ (s i).check (r i) 0) :
    Recorded Γ x (fun i => ((s i).advance (r i) (one i) (he i)).val) := by
  let u := fun i => ((s i).advance (r i) (one i) (he i)).val
  have rows : Word Γ (fun i => listWord (x i) (u i).rows.gens) :=
    Visible.joined input s known r hr
  exact ⟨rows,Visible.central input (E := fun i => (u i).E) (fun i => (u i).rows) rows
    (L := fun i => (u i).E) (fun i => (u i).rows) rows 2
    (fun i => Visible.inner (x i) (s i) (one i) (r i) (he i))⟩

end Ready

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core
