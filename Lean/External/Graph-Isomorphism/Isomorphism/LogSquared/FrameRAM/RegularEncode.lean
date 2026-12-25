module

public import Isomorphism.LogSquared.FrameRAM.RegularEmit

@[expose] public section

/-! # Build a block-diagonal permutation word from the local image indices -/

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

variable {I Y : α → Type} {T : ∀ i, I i → Type}
    {u : ∀ i, RegularOrder (T i) (Y i)}

theorem Read.row (h : Read Γ u) (g : ∀ i, Perm (u i).degree)
    (j : ∀ i, I i) (hj : Num Γ (fun i => Roster.rank (u i).sites (j i)))
    (x : ∀ i, T i (j i) → T i (j i))
    (act : ∀ i t, g i ((u i).slot (.inl ⟨j i,t⟩)) = (u i).slot (.inl ⟨j i,x i t⟩))
    (hx : Num (Γ.bindFin fun i => ((u i).labels (j i)).rows.length)
      (fun z => Roster.rank ((u z.1).labels (j z.1))
        (x z.1 (((u z.1).labels (j z.1)).rows.get z.2)))) :
    Word Γ (fun i => (u i).row (g i) (j i)) := by
  let n := fun i => ((u i).labels (j i)).rows.length
  obtain ⟨size,base⟩ := Roster.block_read (l := fun i => (u i).sites)
    (size := fun i j => ((u i).labels j).rows.length) h.count h.widths j hj
  apply Restrict.flatMap_word (l := fun i => ((u i).labels (j i)).rows)
    (f := fun i t => (u i).field (g i) (.inl ⟨j i,t⟩)) size
  apply (((base.liftFin n).add hx).add (Num.const _ 1)).put.congr
  rintro ⟨i,k⟩
  let y := x i (((u i).labels (j i)).rows.get k)
  have e := (u i).atLabel (j i) (Roster.position ((u i).labels (j i)) y)
  rw [Roster.retrieve] at e
  dsimp only [field]
  rw [act,e]
  rfl

theorem Read.table (h : Read Γ u) (g : ∀ i, Perm (u i).degree)
    (front : Word (Γ.bindFin fun i => (u i).sites.rows.length)
      (fun z => (u z.1).row (g z.1) ((u z.1).sites.rows.get z.2)))
    (y : ∀ i, Y i → Y i)
    (act : ∀ i t, g i ((u i).slot (.inr t)) = (u i).slot (.inr (y i t)))
    (hy : Num (Γ.bindFin fun i => (u i).tail.rows.length)
      (fun z => Roster.rank (u z.1).tail (y z.1 ((u z.1).tail.rows.get z.2)))) :
    Scan.Table Γ g := by
  have a := Restrict.flatMap_word (l := fun i => (u i).sites.rows)
    (f := fun i => (u i).row (g i)) h.count front
  have b := (h.front.liftFin (fun i => (u i).tail.rows.length)).add hy
  have w : Word Γ (fun i => (u i).tail.rows.flatMap fun t => (u i).field (g i) (.inr t)) := by
    apply Restrict.flatMap_word (l := fun i => (u i).tail.rows)
      (f := fun i t => (u i).field (g i) (.inr t)) h.back
    apply (b.add (Num.const _ 1)).put.congr
    rintro ⟨i,k⟩
    dsimp only [field]
    rw [act,right]
  exact (h.degree.put.append (a.append w)).congr fun i => ((u i).emit (g i)).symm

end RegularOrder

end Node

end GI.LogSquared.FrameRAM
end
