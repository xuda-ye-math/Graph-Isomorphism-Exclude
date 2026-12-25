module

public import Isomorphism.LogSquared.LightRAM.Root

@[expose] public section

/-! # Extract the original selection generators from the prefix of the actual action -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead
open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module GI.Position.BudgetTest

namespace Root
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {t : α → ℕ} {x : ∀ i, Root (t i)} {aux : Solver}

section
variable {k : ℕ} (r : Root k)

abbrev prefixAct := (Ordered.outer r.N.A.action r.N.R.positionsDomain).comp r.N.η

theorem prefix_eq : r.N.imageGens.map r.perm = r.N.R.actual.map r.prefixAct := by
  rw [GI.Position.Batches.Mixed.Node.imageGens,List.map_map]
  apply List.map_congr_left
  intro g _
  apply Equiv.Perm.ext
  intro i
  change r.board.rank (((r.N.A.outer r.N.η).rangeRestrict g).val⁻¹⁻¹ (r.board.slot i)) = _
  rw [inv_inv]
  rfl

end

theorem outer (hn : Num Γ (fun i => (x i).N.degree)) (hb : Num Γ (fun i => (x i).b))
    (ha : PermList Γ (fun i => (x i).N.R.actual.map (x i).act)) :
    PermList Γ (fun i => (x i).N.imageGens.map (x i).perm) := by
  have hs := Atom.Pointwise.left_list (fun i => (x i).N.R.actual) (fun i => (x i).prefixAct)
    (fun i => (x i).act) hn hb ha
    (fun i g => EqualizerRAM.left (x i).N.R.positionsDomain (x i).N.R.domain (x i).v
      ((x i).N.η g))
  exact Word.congr hs fun i => congrArg (Codec.permutation _).list.put (x i).prefix_eq.symm

end Root

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
