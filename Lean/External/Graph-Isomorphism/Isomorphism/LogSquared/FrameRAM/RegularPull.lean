module

public import Isomorphism.LogSquared.FrameRAM.RegularArrival

@[expose] public section

/-! # Recover local and passive image indices from arbitrary words in the generated group -/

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
variable {I Y : α → Type} {T : ∀ i, I i → Type} [∀ i j, Group (T i j)]
    {u : ∀ i, RegularOrder (T i) (Y i)}
    (h : Read Γ u) (g : ∀ i, Full (T i) (Y i))
    (hg : Scan.Table Γ (fun i => (u i).action (g i)))

theorem address {I : Type} {T : I → Type} {Y : Type} (v : RegularOrder T Y)
    (j : I) (x : T j) :
    (v.slot (.inl ⟨j,x⟩)).val =
      Roster.offset v.sites.rows (fun i => (v.labels i).rows.length) (Roster.rank v.sites j) +
        Roster.rank (v.labels j) x := by
  have e := v.atLabel j (Roster.position (v.labels j) x)
  rw [Roster.retrieve] at e
  exact e

include h hg

theorem Read.translate (j : ∀ i, I i)
    (hj : Num Γ (fun i => Roster.rank (u i).sites (j i))) (x : ∀ i, T i (j i))
    (hx : Num Γ (fun i => Roster.rank ((u i).labels (j i)) (x i))) :
    Num Γ (fun i => Roster.rank ((u i).labels (j i)) (x i * ((g i).1 (j i))⁻¹)) := by
  have base := (Roster.block_read (l := fun i => (u i).sites)
    (size := fun i j => ((u i).labels j).rows.length) h.count h.widths j hj).2
  have ix : Num Γ (fun i => ((u i).slot (.inl ⟨j i,x i⟩)).val) :=
    (base.add hx).congr fun _ => (address _ _ _).symm
  apply ((hg.apply (j := fun i => (u i).slot (.inl ⟨j i,x i⟩)) ix).sub base).congr
  intro i
  rw [move,address,Nat.add_sub_cancel_left]

theorem Read.atIdentity (j : ∀ i, I i)
    (hj : Num Γ (fun i => Roster.rank (u i).sites (j i)))
    (one : Num Γ (fun i => Roster.rank ((u i).labels (j i)) 1)) :
    Num Γ (fun i => Roster.rank ((u i).labels (j i)) ((g i).1 (j i))) := by
  have inv : Scan.Table Γ (fun i => (u i).action (g i)⁻¹) :=
    (hg.inv h.degree).congr fun i => congrArg (Codec.permutation _).put
      (map_inv (u i).action (g i)).symm
  apply (h.translate (fun i => (g i)⁻¹) inv j hj (fun _ => 1) one).congr
  intro i
  simp only [Prod.fst_inv,Pi.inv_apply,inv_inv,one_mul]

theorem Read.passive (y : ∀ i, Y i)
    (hy : Num Γ (fun i => Roster.rank (u i).tail (y i))) :
    Num Γ (fun i => Roster.rank (u i).tail ((g i).2 (y i))) := by
  have ix : Num Γ (fun i => ((u i).slot (.inr (y i))).val) :=
    (h.front.add hy).congr fun _ => (right _ _).symm
  apply ((hg.apply (j := fun i => (u i).slot (.inr (y i))) ix).sub h.front).congr
  intro i
  rw [RegularOrder.passive,right,Nat.add_sub_cancel_left]

end RegularOrder

end Node

end GI.LogSquared.FrameRAM
end
