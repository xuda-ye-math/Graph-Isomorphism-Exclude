module

public import Isomorphism.LogSquared.FrameRAM.RegularEncode

@[expose] public section

/-! # Read the two parts of each generator and assemble the ordered list -/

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

abbrev atIndex (u : ∀ i, RegularOrder (T i) (Y i))
    (z : Σ i, Fin (u i).sites.rows.length) := (u z.1).sites.rows.get z.2

structure Moves (Γ : Formula.Context α) {I Y : α → Type} {T : ∀ i, I i → Type}
    [∀ i j, Group (T i j)] (u : ∀ i, RegularOrder (T i) (Y i))
    (g : ∀ i, Full (T i) (Y i)) : Prop where
  labels : Num ((Γ.bindFin fun i => (u i).sites.rows.length).bindFin fun z =>
    ((u z.1).labels (atIndex u z)).rows.length)
    (fun z => Roster.rank ((u z.1.1).labels (atIndex u z.1))
      ((((u z.1.1).labels (atIndex u z.1)).rows.get z.2) * ((g z.1.1).1 (atIndex u z.1))⁻¹))
  tail : Num (Γ.bindFin fun i => (u i).tail.rows.length)
    (fun z => Roster.rank (u z.1).tail ((g z.1).2 ((u z.1).tail.rows.get z.2)))

theorem Read.action (h : Read Γ u) (g : ∀ i, Full (T i) (Y i)) (hg : Moves Γ u g) :
    Scan.Table Γ (fun i => (u i).action (g i)) := by
  refine h.table _ ?_ (fun i => (g i).2) (fun i => (u i).passive _) hg.tail
  let n := fun i => (u i).sites.rows.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hj : Num (Γ.bindFin n) (fun z => Roster.rank (u z.1).sites (atIndex u z)) :=
    (Num.finIndex Γ n).congr fun _ => (Roster.rank_at _ _).symm
  exact (h.pull inc).row (fun z => (u z.1).action (g z.1)) (atIndex u) hj
    (fun z x => x * ((g z.1).1 (atIndex u z))⁻¹)
    (fun z => (u z.1).move _ _) hg.labels

theorem Read.list (h : Read Γ u) {H : α → Type}
    (s : ∀ i, List (H i)) (f : ∀ i, H i → Full (T i) (Y i))
    (hs : Num Γ (fun i => (s i).length))
    (act : Moves (Γ.bindFin fun i => (s i).length)
      (fun z => u z.1) (fun z => f z.1 ((s z.1).get z.2))) :
    PermList Γ (fun i => (s i).map (fun g => (u i).action (f i g))) := by
  let n := fun i => (s i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply PermList.build (hs.congr fun _ => (List.length_map _).symm)
  apply (Restrict.flatMap_word (l := s)
    (f := fun i x => (Codec.permutation (u i).degree).put ((u i).action (f i x))) hs
    ((h.pull inc).action _ act)).congr
  intro i
  rw [List.flatMap_map]

end RegularOrder

end Node

end GI.LogSquared.FrameRAM
end
