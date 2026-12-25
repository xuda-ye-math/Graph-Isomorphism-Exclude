module

public import Isomorphism.LogSquared.FrameRAM.Subtable

@[expose] public section

/-! # Read the original rank at any position in a restricted alphabet -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open scoped _root_.Classical

namespace Subtable
variable {U V : α → Type} {f : ∀ i, U i → V i} {v : ∀ i, CoverTable (V i)}
    {h : ∀ i, Function.Injective (f i)}

abbrev Read (Γ : Formula.Context α) {U V : α → Type} (f : ∀ i, U i → V i)
    (v : ∀ i, CoverTable (V i)) (h : ∀ i, Function.Injective (f i)) :=
  Archive.Visible Γ (fun i y => Codec.nat.put (Roster.rank (v i) (f i y)) ++ [])
    (fun i => (table (f i) (v i) (h i)).rows)

theorem read (f : ∀ i, U i → V i) (h : ∀ i, Function.Injective (f i))
    (n : Num Γ (fun i => (v i).rows.length))
    (k : Num (Γ.bindFin fun i => (v i).rows.length)
      (fun z => bit ((v z.1).rows.get z.2 ∈ Set.range (f z.1)))) :
    Read Γ f v h := by
  have a : Archive.Visible Γ (fun i y => Codec.nat.put (Roster.rank (v i) y) ++ [])
      (fun i => (v i).rows) := by
    apply Archive.visible n
    apply (Num.finIndex Γ _).put.congr
    intro z
    simp only [Roster.rank_at,List.append_nil]
  have b := a.filter (fun i y => decide (y ∈ Set.range (f i)))
    (k.congr fun _ => congrArg bit (decide_eq_true_eq.symm))
  apply Archive.Records.congr b
  intro i
  dsimp only
  erw [← expanded (f i) (h i) (v i),List.map_map]
  rfl

theorem Read.rank (w : Read Γ f v h) (x : ∀ i, U i)
    (r : Num Γ (fun i => Roster.rank (table (f i) (v i) (h i)) (x i))) :
    Num Γ (fun i => Roster.rank (v i) (f i (x i))) := by
  apply (w.get (fun i => Roster.position _ (x i)) r).headField.congr
  intro i
  rw [Roster.retrieve,field_zero]

end Subtable

end GI.LogSquared.FrameRAM
end
