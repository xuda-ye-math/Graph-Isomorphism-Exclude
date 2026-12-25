module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixHalves

@[expose] public section

/-! # Prepend one vector or one covector without changing the opposite list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

open GI.LogSquared.Models
namespace Roster
variable {X Y : α → Type} {v : ∀ i, CoverTable (X i)} {f : ∀ i, CoverTable (Y i)}
    {x : ∀ i, List (X i) × List (Y i)}

theorem cons {s : α → List ℕ} {j : α → ℕ} (h : Word Γ (fun i => Codec.nat.list.put (s i)))
    (hj : Num Γ j) : Word Γ (fun i => Codec.nat.list.put (j i :: s i)) := by
  have tail : Word Γ (fun i => (s i).flatMap Codec.nat.put) :=
    (h.afterFields (Num.const Γ 1)).congr (fun _ => Restrict.after_one _ _)
  exact ((count h).add (Num.const _ 1)).put.append (hj.put.append tail)

theorem vector (h : Word Γ (fun i => stamp (v i) (f i) (x i)))
    {j : ∀ i, X i} (hj : Num Γ (fun i => rank (v i) (j i))) :
    Word Γ (fun i => stamp (v i) (f i) (Pairs.add (.inl (j i)) (x i))) := by
  obtain ⟨l,r⟩ := halves h
  exact (cons l hj).append r

theorem form (h : Word Γ (fun i => stamp (v i) (f i) (x i)))
    {j : ∀ i, Y i} (hj : Num Γ (fun i => rank (f i) (j i))) :
    Word Γ (fun i => stamp (v i) (f i) (Pairs.add (.inr (j i)) (x i))) := by
  obtain ⟨l,r⟩ := halves h
  exact l.append (cons r hj)

abbrev Seen (Γ : Formula.Context α) (v : ∀ i, CoverTable (X i)) (f : ∀ i, CoverTable (Y i))
    (l : ∀ i, List (List (X i) × List (Y i))) :=
  Archive.Visible Γ (fun i => stamp (v i) (f i)) l

theorem append {l r : ∀ i, List (List (X i) × List (Y i))}
    (hl : Seen Γ v f l) (hr : Seen Γ v f r) : Seen Γ v f (fun i => l i ++ r i) :=
  (Archive.Records.append hl hr).congr (fun _ => List.map_append.symm)

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
