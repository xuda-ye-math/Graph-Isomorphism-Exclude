module

public import Isomorphism.LogSquared.FrameRAM.BatchKernel
public import Isomorphism.LogSquared.FrameRAM.Coefficients
public import GIMachine.Quartic.Solvable.Inspect.Compare

@[expose] public section

/-! # Detect the projective commutator on a displayed prime basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Positions.Discrepancy GI.RAM.First.Quartic.LabelScheme
open GI.RAM.Auxiliary.SingleExponential.BasisRAM

theorem exact_iff (v : Node) (g k : v.H) :
    Exact v.v.q.task.action g k ↔ ∀ j, v.operator g (v.operator k (v.native j)) =
      v.operator k (v.operator g (v.native j)) := by
  refine ⟨fun h i => h _,fun h x => ?_⟩
  let f := fun b : v.H => (v.operator b).toLinearMap.restrictScalars v.Z
  have e : (f g).comp (f k) = (f k).comp (f g) := v.native.ext h
  exact DFunLike.congr_fun e x

set_option maxHeartbeats 650000 in
theorem Data.exactBit (h : Data Γ a) (g k : ∀ i, (a i).H)
    (hg : Scan.Table Γ (fun i => (a i).act (g i)))
    (hk : Scan.Table Γ (fun i => (a i).act (k i))) :
    Num Γ (fun i => bit (Exact (a i).v.q.task.action (g i) (k i))) := by
  let n := fun i => (a i).B.n * (a i).B.e
  let x := fun z : Σ i, Fin (n i) => (a z.1).native z.2
  have hn : Num Γ n := h.n.mul h.field.size
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hx : Word (Γ.bindFin n) (fun z => (a z.1).put (x z)) := (h.target.liftFin n).entry Sigma.snd (Num.finIndex Γ n)
  have y := h.move inc (fun z => g z.1) x (hg.liftFin n) hx
  have w := h.move inc (fun z => k z.1) x (hk.liftFin n) hx
  have t := h.move inc (fun z => g z.1) (fun z => (a z.1).operator (k z.1) (x z)) (hg.liftFin n) w
  have u := h.move inc (fun z => k z.1) (fun z => (a z.1).operator (g z.1) (x z)) (hk.liftFin n) y
  apply (bit_forall (q := fun i j =>
    (a i).operator (g i) ((a i).operator (k i) ((a i).native j)) =
    (a i).operator (k i) ((a i).operator (g i) ((a i).native j))) hn
    (Inspect.equal (fun z => (a z.1).tape)
      (fun z => (a z.1).operator (g z.1) ((a z.1).operator (k z.1) (x z)))
      (fun z => (a z.1).operator (k z.1) ((a z.1).operator (g z.1) (x z))) t u)).congr
  intro i
  exact congrArg bit (propext (exact_iff _ _ _).symm)

end Node

end GI.LogSquared.FrameRAM
end
