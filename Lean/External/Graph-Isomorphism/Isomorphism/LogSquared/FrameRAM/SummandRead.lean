module

public import Isomorphism.LogSquared.FrameRAM.SummandOrder

@[expose] public section

/-! # Read the ordered set of factors and the kernel of each projection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
namespace Plan
variable (p : Plan)

def kernel (k : Fin p.length) : List p.v.G :=
  centralize p.v.D p.π p.onto p.s p.full p.t p.ker (p.seed k) (p.atom k)
    ((p.stage k.val).perfect (p.active k)) (p.bounded.subgroup _) p.s

theorem generated (k : Fin p.length) : listGroup (p.kernel k) = (p.projection (p.index k)).ker := by
  refine (centralize_eq p.v.D p.π p.onto p.s p.full p.t p.ker (p.seed k) (p.atom k)
    ((p.stage k.val).perfect (p.active k)) (p.bounded.subgroup _) p.s).trans ?_
  rw [p.full,top_inf_eq,p.central]

end Plan

variable {p : α → Plan} {main : CFSG}
abbrev Inputs (Γ : Formula.Context α) (main : CFSG) (p : α → Plan) :=
  @Socle.Input _ (Clock.short main) α Γ (fun i => (p i).job)

namespace Inputs
variable (h : Inputs Γ main p)
include h

theorem liftFin (n : α → ℕ) : Inputs (Γ.bindFin n) main (fun i => p i.1) := by
  let _ := Clock.short main
  exact Socle.Input.pull h (Δ := Γ.bindFin n) (fun z => z.1) some (fun _ _ => rfl)

theorem ended {j : α → ℕ} (hj : Num Γ j) :
    Num Γ (fun i => bit ((p i).ended (j i))) := by
  let _ := Clock.short main
  exact Socle.Input.closed (p := fun i => (p i).job)
    (c := fun i => (p i).stage (j i)) h (Socle.Input.current h hj)

theorem length : Num Γ (fun i => (p i).length) := by
  let _ := Clock.short main
  let n := fun i => (p i).job.count + 1
  let j : ∀ i, Fin (n i) := fun i => ⟨(p i).length,Nat.lt_succ_of_le (p i).short⟩
  have hn : Num Γ n := (Socle.Input.count h).add (Num.const _ 1)
  have he := ended (p := fun z : Σ i, Fin (n i) => p z.1) (liftFin h n) (Num.finIndex Γ n)
  exact firstFin (n := n) (p := fun i k => (p i).ended k.val) hn he j
    (fun i => (p i).final) (fun i _ lt => (p i).active ⟨_,lt⟩)

theorem kernel {k : ∀ i, Fin (p i).length} (hk : Num Γ (fun i => (k i).val)) :
    PermList Γ (fun i => ((p i).kernel (k i)).map (p i).v.act) := by
  let _ := Clock.short main
  have hs := Socle.Input.chosen (c := fun i => (p i).stage (k i).val)
    h (Socle.Input.current h hk) (fun i => (p i).active (k i))
  exact GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.centralizes
    (fun i => (p i).v) (fun i => ∀ j, (p i).T j)
    (fun i => (p i).π) (fun i => (p i).onto) (fun i => (p i).d)
    (fun i => (p i).s) (fun i => (p i).full) (fun i => (p i).t) (fun i => (p i).ker)
    (fun i => (p i).seed (k i)) (fun i => (p i).atom (k i))
    (fun i => ((p i).stage (k i).val).perfect ((p i).active (k i)))
    (fun i => (p i).bounded.subgroup _) (fun i => (p i).s)
    h.degree h.param h.scale h.five h.roots h.ker hs h.roots

end Inputs

end Summand

end Node

end GI.LogSquared.FrameRAM
end
