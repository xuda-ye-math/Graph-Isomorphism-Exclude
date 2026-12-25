module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairReader

@[expose] public section

/-! # Charge the two stabilizer predicates to the same local alphabet -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Coordinates
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.Position.Equalizer GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead RowPoints

namespace Correction
open GI.LogSquared.Models
attribute [local instance] vectorEq heavyVectors formEq forms

theorem vecCount (a : PointBoard) (k : Heavy a.A a.w a.u) :
    a.heavySize k = @Fintype.card _ (heavyVectors a.D (Main a.D).subtype (main_names a.D) k) :=
  letI := heavyVectors a.D (Main a.D).subtype (main_names a.D) k
  (CoverTable.length (a.vecAt k)).trans Nat.card_eq_fintype_card

theorem formCount (a : PointBoard) (k : Heavy a.A a.w a.u) :
    a.heavySize k = @Fintype.card _ (forms a.D (Main a.D).subtype (main_names a.D) k) :=
  letI := heavyVectors a.D (Main a.D).subtype (main_names a.D) k
  letI := forms a.D (Main a.D).subtype (main_names a.D) k
  (vecCount a k).trans (Fintype.card_congr (a.dualName k))

variable [∀ i, Fintype (x i).I]
    (h : Names Γ x) (s : Sizes Γ x) (l : FixedLetters Γ x)
    (t : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      SizeAt Δ (fun i => x (e i)))
include h s l t

theorem vectorReader : VectorAccess (fun i => vecCode (x i)) Γ := by
  intro β Δ e inc y hy
  obtain ⟨a,b⟩ := (h.pull inc).vectorEntry (s.pull inc) y hy
  refine ⟨(t inc (fun i => (y i).1) a).congr fun i => vecCount _ _,?_⟩
  exact fun g hg => l.vector inc g hg y a b

theorem formReader : FormAccess (fun i => formCode (x i)) Γ := by
  intro β Δ e inc y hy
  obtain ⟨a,b⟩ := (h.pull inc).formEntry (s.pull inc) y hy
  refine ⟨(t inc (fun i => (y i).1) a).congr fun i => formCount _ _,?_⟩
  exact fun g hg => l.form inc g hg y a b

end Correction

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
