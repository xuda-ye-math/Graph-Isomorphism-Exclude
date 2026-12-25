module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixBlockIndices
public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixAdd

@[expose] public section

/-! # Enumerate both kinds of extensions at a fixed site -/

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

variable {I : α → Type} {V W : ∀ i, I i → Type}

def insertAt {J : Type} {A B : J → Type}
    (m : List (Σ k, A k) × List (Σ k, B k)) (j : J) (w : A j ⊕ B j) :
    List (Σ k, A k) × List (Σ k, B k) :=
  match w with
  | .inl y => Pairs.add (.inl (Sigma.mk j y)) m
  | .inr y => Pairs.add (.inr (Sigma.mk j y)) m

theorem letters (l : ∀ i, CoverTable (I i)) (t : ∀ i j, CoverTable (V i j))
    (u : ∀ i j, CoverTable (W i j))
    (g : ∀ i, CoverTable (Σ j, V i j)) (k : ∀ i, CoverTable (Σ j, W i j))
    (e : ∀ i, (g i).rows = (l i).rows.flatMap (fun j => (t i j).rows.map (Sigma.mk j)))
    (d : ∀ i, (k i).rows = (l i).rows.flatMap (fun j => (u i j).rows.map (Sigma.mk j)))
    (eq : ∀ i j, (u i j).rows.length = (t i j).rows.length)
    (n : Num Γ (fun i => (l i).rows.length))
    (widths : Num (Γ.bindFin fun i => (l i).rows.length)
      (fun z => (t z.1 ((l z.1).rows.get z.2)).rows.length))
    (m : ∀ i, List (Σ j, V i j) × List (Σ j, W i j))
    (h : Word Γ (fun i => stamp (g i) (k i) (m i)))
    (a : ∀ i, I i) (ha : Num Γ (fun i => rank (l i) (a i))) :
    Archive.Visible Γ (fun i w => stamp (g i) (k i) (insertAt (m i) (a i) w))
      (fun i => (t i (a i)).rows.map Sum.inl ++ (u i (a i)).rows.map Sum.inr) := by
  obtain ⟨nv,vv⟩ := block_indices l t g e n widths a ha
  obtain ⟨nf,ff⟩ := block_indices l u k d n (widths.congr fun z => (eq z.1 _).symm) a ha
  let enc := fun i w => stamp (g i) (k i) (insertAt (m i) (a i) w)
  have p := Archive.map (Γ := Γ) (f := enc) (fun i => (t i (a i)).rows)
    (fun _ => Sum.inl) nv (vector (h.liftFin _) vv)
  have q := Archive.map (Γ := Γ) (f := enc) (fun i => (u i (a i)).rows)
    (fun _ => Sum.inr) nf (form (h.liftFin _) ff)
  exact (Archive.Records.append p q).congr (fun _ => List.map_append.symm)

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
