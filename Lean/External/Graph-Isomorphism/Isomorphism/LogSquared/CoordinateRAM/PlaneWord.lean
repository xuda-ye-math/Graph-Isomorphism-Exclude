module

public import Isomorphism.LogSquared.CoordinateRAM.DecodedOmega
public import GIReduce.LogSquared.Coordinates.PlaneWalk

@[expose] public section

/-! # Bound every residual vector table by the encoded input list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace PolarPlay

open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Orthogonal QuadraticMap Module

open GI.LogSquared.Coordinates.Native.PlaneScan
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {S : ∀ i, Stage (A i)}

def stageWord {B : Format} {m : ℕ} {A : Matrix (Fin m) (Fin m) B.K} (s : Stage A) :=
  receipts ((s.table.rows.map (fun x => packRow B.pack (s.embed x))).map id)

theorem stageLength {B : Format} {m : ℕ} {A : Matrix (Fin m) (Fin m) B.K} (s : Stage A)
    (j : ℕ) : (stageWord (s.walk j)).length ≤ (stageWord s).length := by
  have hw (d : Stage A) : stageWord d = receipts (d.vectors.map (packRow B.pack)) := by
    rw [stageWord,List.map_id_fun,id_eq,Stage.vectors,List.map_map]
    rfl
  have u := (s.walk_vectors j).map (packRow B.pack)
  rw [hw,hw,receipts,receipts,List.length_append,List.length_append,Codec.nat_length,
    Codec.nat_length]
  exact Nat.add_le_add (Nat.add_le_add_right u.length_le 1) (u.flatMap wrap).length_le

theorem displayStage (s : Space Γ B m) (a : Grid Γ B m A)
    (w : Word Γ (fun i => stageWord (S i))) :
    PlaneList Γ B m A (fun i => (S i).Q) (fun i => (S i).embed) (fun i => (S i).table) :=
  ⟨⟨s,a,fun i => (S i).value⟩,w⟩

theorem stepStage (s : Space Γ B m) (a : Grid Γ B m A)
    (w : Word Γ (fun i => stageWord (S i))) (hd : ∀ i, 3 ≤ (S i).dim) :
    Word Γ (fun i => stageWord ((S i).after ((S i).plane (hd i)))) := by
  have f := displayStage (S := S) s a w
  have h := f.pick (fun i => (S i).regular) hd
  exact (f.tail h).rows

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
