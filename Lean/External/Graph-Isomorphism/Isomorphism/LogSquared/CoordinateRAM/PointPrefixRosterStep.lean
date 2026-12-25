module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixAdd

@[expose] public section

/-! # Generate the next roster level in vector and then covector order -/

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

variable {l : ∀ i, List (List (X i) × List (Y i))}

theorem empty (v : ∀ i, CoverTable (X i)) (f : ∀ i, CoverTable (Y i)) :
    Seen Γ v f (fun _ => [([],[])]) :=
  Archive.single (x := fun _ => codec.put ([],[])) (Word.const _ _)

theorem vectorRows (h : Seen Γ v f l) (n : Num Γ (fun i => (v i).rows.length)) :
    Seen Γ v f (fun i => (v i).rows.flatMap fun t => (l i).map (Pairs.add (.inl t))) := by
  let m := fun i => (v i).rows.length
  let k := fun z : Σ i, Fin (m i) => (l z.1).length
  have r : Num (Γ.bindFin m) (fun z => rank (v z.1) ((v z.1).rows.get z.2)) :=
    (Num.finIndex Γ m).congr (fun z => (rank_at (v z.1) z.2).symm)
  have g := Archive.Visible.liftFin h m
  apply Archive.flatMap (fun i => (v i).rows)
    (fun i t => (l i).map (Pairs.add (.inl t))) n
  refine Archive.map (Γ := Γ.bindFin m) (f := fun z => stamp (v z.1) (f z.1))
    (fun z => l z.1)
    (fun z => Pairs.add (.inl ((v z.1).rows.get z.2))) g.count ?_
  exact vector g.entries (r.liftFin k)

theorem formRows (h : Seen Γ v f l) (n : Num Γ (fun i => (f i).rows.length)) :
    Seen Γ v f (fun i => (f i).rows.flatMap fun t => (l i).map (Pairs.add (.inr t))) := by
  let m := fun i => (f i).rows.length
  let k := fun z : Σ i, Fin (m i) => (l z.1).length
  have r : Num (Γ.bindFin m) (fun z => rank (f z.1) ((f z.1).rows.get z.2)) :=
    (Num.finIndex Γ m).congr (fun z => (rank_at (f z.1) z.2).symm)
  have g := Archive.Visible.liftFin h m
  apply Archive.flatMap (fun i => (f i).rows)
    (fun i t => (l i).map (Pairs.add (.inr t))) n
  refine Archive.map (Γ := Γ.bindFin m) (f := fun z => stamp (v z.1) (f z.1))
    (fun z => l z.1)
    (fun z => Pairs.add (.inr ((f z.1).rows.get z.2))) g.count ?_
  exact form g.entries (r.liftFin k)

theorem next (h : Seen Γ v f l) (nv : Num Γ (fun i => (v i).rows.length))
    (nf : Num Γ (fun i => (f i).rows.length)) :
    Seen Γ v f (fun i => ([],[]) ::
      (Pairs.alphabet (v i).rows (f i).rows).flatMap (fun t => (l i).map (Pairs.add t))) := by
  apply Archive.Visible.congr (append (empty v f) (append (vectorRows h nv) (formRows h nf)))
  intro i
  simp only [Pairs.alphabet,List.flatMap_append,List.flatMap_map,List.singleton_append]

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
