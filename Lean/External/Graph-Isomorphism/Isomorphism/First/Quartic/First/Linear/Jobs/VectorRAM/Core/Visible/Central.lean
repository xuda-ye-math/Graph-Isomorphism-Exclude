module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Points

@[expose] public section

/-!
# The centralizer of the current subgroup and the center after extension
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

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

variable (h : Ready Γ x) {E L : ∀ i, Subgroup (x i).A.top.ker}
    (c : ∀ i, (x i).A.CoreRows (E i))
    (hc : Word Γ (fun i => listWord (x i) (c i).gens))

include h hc in
theorem central (l : ∀ i, (x i).A.CoreRows (L i))
    (hl : Word Γ (fun i => listWord (x i) (l i).gens))
    (j : ℕ) (hb : ∀ i z, z ∈ E i →
      Nat.card (Set.range fun y : L i => y.val⁻¹*z*y.val) ≤ (x i).u^j) :
    Word Γ (fun i => listWord (x i) ((c i).central (l i) ((x i).u^j) (hb i)).gens) := by
  let : ∀ i, DecidableEq (x i).A.top.ker := fun i => (x i).A.kernelEq
  refine many (fun i => Initial.view (x i)) (Y := fun i => (x i).A.top.ker)
    (fun i => motion (x i)) (fun i => (c i).points) (fun i => (l i).gens)
    (k := fun i => (x i).u^j) h.data.degree (power h j)
    (fun i => Nat.pow_le_pow_left (width (x i)) _) (fun i => (l i).short) hl
    (count c hc) ?_ (points h c hc)
  intro i z hz
  erw [(l i).generated]
  exact small_conjugates (x i).A.denote (x i).A.top.ker (L i) z
    (hb i z ((c i).points_generated.le (Subgroup.subset_closure hz)))

theorem top (q : Jobs.Transport.Query) (s : Core.State q) (one : s.OneType)
    (z : q.A.top.ker) (hz : z ∈ s.E) :
    Nat.card (Set.range fun y : (⊤ : Subgroup q.A.top.ker) => y.val⁻¹*z*y.val) ≤ q.u^5 := by
  have e : (Set.range fun y : (⊤ : Subgroup q.A.top.ker) => y.val⁻¹*z*y.val) =
      Set.range (fun y : q.A.top.ker => y⁻¹*z*y) := by
    ext a
    exact ⟨fun ⟨y,hy⟩ => ⟨y.val,hy⟩,fun ⟨y,hy⟩ => ⟨⟨y,Subgroup.mem_top _⟩,hy⟩⟩
  rw [e]
  exact s.outer_bound one z hz

end Visible

namespace Ready

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

variable (input : Ready Γ x) (s : ∀ i, Core.State (x i)) (known : Recorded Γ x s)
    (one : ∀ i, (s i).OneType)
    (r : ∀ i, (x i).A.CoreRadical (s i).E)
    (hr : Word Γ (fun i => listWord (x i) (r i).rows.gens))

include input known one in
theorem central :
    Word Γ (fun i => listWord (x i) ((s i).central (one i)).gens) :=
  Visible.central input (fun i => (s i).rows) known.rows
    (L := fun _ => ⊤) (fun i => CoreRows.roots (x i).A)
    (Initial.compact input) 5 (fun i => Visible.top (x i) (s i) (one i))

end Ready

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core
