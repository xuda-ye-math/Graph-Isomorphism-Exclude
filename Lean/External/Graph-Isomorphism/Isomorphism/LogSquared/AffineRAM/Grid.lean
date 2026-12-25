module

public import Isomorphism.LogSquared.AffineRAM.Columns

@[expose] public section

/-! # Greedy matching after a complete square of externally charged cells -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.RAM.Quartic
open GI.LogSquared.Affine (Rows)
open GI.LogSquaredBudget (domain domain_le product sum power)
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

open GI.RAM.First.Quartic.Inflation.Affine GI.Tables

theorem independent {m n : α → ℕ} (T : ∀ i, Grid (Perm (m i))) (eq : ∀ i, (T i).rows = n i)
    (hn : Num Γ n) (hm : Num Γ m)
    (s : ∀ i, Fin (T i).rows → Fin (T i).rows → Script)
    (h : Batch.Pairs Γ s (fun i a b => Meet.tag ((T i).cell a b))) :
    Plays Γ (fun i => (Wide.Equations.pairs (T i).rows).flatMap (fun z => s i z.1 z.2))
      (fun i => Meet.tag (Seed.independent (Short.ambient (m i)) (T i))) := by
  have k := hn.congr (fun i => (eq i).symm)
  have g : Batch.Pairs Γ s
      (fun i a b => reply (Short.ambient (m i)).action ((T i).cell a b)) := by
    intro β Δ e r he a b ha hb
    apply (h e r he a b ha hb).congr (fun _ => rfl)
    intro i
    exact congrArg (Payload.cosetCodec (m (e i))).option.put (Seed.project_id _).symm
  apply (Plays.square k g).finish
  intro β f w
  exact Seed.independent_word (fun i => Short.ambient (m (f i))) (fun i => T (f i))
    (hm.reindex f) (k.reindex f) (w.congr fun i =>
      Batch.packed_grid (Short.ambient (m (f i))) (T (f i)).cell)

end GI.LogSquared.ProjectionRAM.ModuleStep
end
