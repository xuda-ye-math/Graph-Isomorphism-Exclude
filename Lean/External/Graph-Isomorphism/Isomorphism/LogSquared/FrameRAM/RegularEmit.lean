module

public import Isomorphism.LogSquared.FrameRAM.RegularChart

@[expose] public section

/-! # Emit the actual permutation fields in their numerical order -/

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
namespace RegularOrder
variable {I : Type} {T : I → Type} {Y : Type} (u : RegularOrder T Y)

def field (g : Perm u.degree) (z : Points T Y) := Codec.nat.put ((g (u.slot z)).val + 1)

def row (g : Perm u.degree) (j : I) :=
  (u.labels j).rows.flatMap fun x => u.field g (.inl ⟨j,x⟩)

theorem front_map (g : Perm u.degree) :
    (List.ofFn fun j : Fin u.front.rows.length =>
      g (Fin.castLE (Nat.le_add_right u.front.rows.length u.tail.rows.length) j)) =
      u.front.rows.map (fun z => g (u.slot (.inl z))) := by
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext j
  apply congrArg g
  apply Fin.ext
  change j.val = (u.slot (.inl (u.front.rows.get j))).val
  exact (Roster.rank_at u.front j).symm.trans (u.left (u.front.rows.get j).1
    (u.front.rows.get j).2).symm

theorem back_map (g : Perm u.degree) :
    (List.ofFn fun j : Fin u.tail.rows.length =>
      g (Fin.natAdd u.front.rows.length j)) =
      u.tail.rows.map (fun y => g (u.slot (.inr y))) := by
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext j
  apply congrArg g
  apply Fin.ext
  change u.front.rows.length + j.val = (u.slot (.inr (u.tail.rows.get j))).val
  rw [right,Roster.rank_at]

theorem emit (g : Perm u.degree) :
    (Codec.permutation u.degree).put g =
      Codec.nat.put u.degree ++ (u.sites.rows.flatMap (u.row g) ++
        u.tail.rows.flatMap fun y => u.field g (.inr y)) := by
  rw [permutation_put,entries]
  apply congrArg (List.append (Codec.nat.put u.degree))
  change (List.ofFn (fun i : Fin (u.front.rows.length + u.tail.rows.length) =>
    g i)).flatMap _ = _
  rw [List.ofFn_add,List.flatMap_append,u.front_map,u.back_map]
  simp only [front,GI.LogSquared.Positions.Mixed.Chart.together,List.flatMap_map,
    List.flatMap_assoc]
  rfl

end RegularOrder

end Node

end GI.LogSquared.FrameRAM
end
