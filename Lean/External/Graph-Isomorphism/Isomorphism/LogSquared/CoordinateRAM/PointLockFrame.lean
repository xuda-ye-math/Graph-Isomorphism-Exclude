module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockEntry

@[expose] public section

/-! # Reduce a frame stabilizer to tests on individual local vectors and covectors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.Position.Equalizer GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Affine.Chart GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead

open GI.LogSquared.Positions

structure FixedLetters (Γ : Formula.Context α) (x : α → PointBoard) : Prop where
  vector : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, Main (x (e i)).D, Scan.Table Δ (fun i => (x (e i)).fullAction (g i).val) →
    ∀ v : ∀ i, (globalHeavy (x (e i)).D).Vectors,
      Num Δ (fun i => ((x (e i)).numberAt (v i).1.val).val) →
      Num Δ (fun i => Roster.rank ((x (e i)).vecAt (v i).1) (v i).2) →
      Num Δ (fun i => bit (g i ∈ (globalHeavy (x (e i)).D).atVector (v i)))
  form : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, Main (x (e i)).D, Scan.Table Δ (fun i => (x (e i)).fullAction (g i).val) →
    ∀ v : ∀ i, (globalHeavy (x (e i)).D).Forms,
      Num Δ (fun i => ((x (e i)).numberAt (v i).1.val).val) →
      Num Δ (fun i => Roster.rank ((x (e i)).formAt (v i).1) (v i).2) →
      Num Δ (fun i => bit (g i ∈ (globalHeavy (x (e i)).D).atForm (v i)))

theorem FixedLetters.frame [∀ i, Fintype (x i).I]
    (f : FixedLetters Γ x) (h : Names Γ x) (s : Sizes Γ x)
    (g : ∀ i, Main (x i).D) (hg : Scan.Table Γ (fun i => (x i).fullAction (g i).val))
    (m : ∀ i, (globalHeavy (x i).D).Frame)
    (hm : Word Γ (fun i => Roster.stamp (x i).vectorList (x i).formList (m i))) :
    Num Γ (fun i => bit (g i ∈ (globalHeavy (x i).D).row (m i))) := by
  obtain ⟨v,w⟩ := Roster.halves (v := fun i => (x i).vectorList) (f := fun i => (x i).formList)
    (x := m) hm
  have p := Roster.listAll (v := fun i => (x i).vectorList) (fun i => (m i).1)
    (fun i y => g i ∈ (globalHeavy (x i).D).atVector y) v (by
      intro β Δ e inc y hy
      obtain ⟨a,b⟩ := (h.pull inc).vectorEntry (s.pull inc) y hy
      exact f.vector inc (fun i => g (e i)) (Word.weaken hg inc) y a b)
  have q := Roster.listAll (v := fun i => (x i).formList) (fun i => (m i).2)
    (fun i y => g i ∈ (globalHeavy (x i).D).atForm y) w (by
      intro β Δ e inc y hy
      obtain ⟨a,b⟩ := (h.pull inc).formEntry (s.pull inc) y hy
      exact f.form inc (fun i => g (e i)) (Word.weaken hg inc) y a b)
  apply (bit_and p q).congr
  intro i
  rw [Named.row_eq,Subgroup.mem_inf,Tests.mem,Tests.mem]

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
