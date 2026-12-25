module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairCounts
public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRosterLive

@[expose] public section

/-! # Build the common frame catalogue in displayed rank order -/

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
open GI.Position.Batches GI.LogSquared.Positions.Mixed
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
attribute [local instance] vectorEq heavyVectors formEq forms

variable [∀ i, Fintype (x i).I] {r : α → ℕ}

theorem displayRanks (L : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    (h : Names Γ x) (width : Num Γ r) (room : JobTape.Room Γ r)
    (l : FixedLetters Γ x)
    (t : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      SizeAt Δ (fun i => x (e i)))
    (p : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      PairAt Δ (fun i => x (e i))) :
    Display (fun i => vecCode (x i)) (fun i => formCode (x i)) r Γ := by
  obtain ⟨m,hm,bound⟩ := room
  have s := h.readSizes t
  have nv := s.total h
  have nf := nv.congr fun i => (x i).forms_size.symm
  have scan : Roster.Seen Γ (fun i => (x i).vectorList) (fun i => (x i).formList)
      (fun i => scheduleFrames (x i) (r i)) :=
    Roster.scan (v := fun i => (x i).vectorList) (f := fun i => (x i).formList)
      nv nf ((Num.const Γ 4).mul width) (Cap.fixed_power hm 16)
      (fun i _ hd => (x i).frameCount (L i) (bound i) hd)
  refine ⟨alphabetVisible (fun i => (x i).vectorList.rows)
      (fun i => Roster.rank (x i).vectorList) nv (fun i => Roster.rank_at _),
    alphabetVisible (fun i => (x i).formList.rows)
      (fun i => Roster.rank (x i).formList) nf (fun i => Roster.rank_at _),
    vectorReader h s l t,formReader h s l t,pairReader h s p,Archive.Visible.count scan,?_⟩
  intro β Δ e inc j hj
  let q := fun i => (scheduleFrames (x (e i)) (r (e i))).get (j i)
  have raw := (Archive.Visible.pull scan e inc.port inc.value).get j hj
  obtain ⟨a,b⟩ := Roster.halves (v := fun i => (x (e i)).vectorList)
    (f := fun i => (x (e i)).formList) (x := q) raw
  exact ⟨marksVisible (fun i => (q i).1) (fun i => Roster.rank (x (e i)).vectorList) a,
    marksVisible (fun i => (q i).2) (fun i => Roster.rank (x (e i)).formList) b⟩

end Correction

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
