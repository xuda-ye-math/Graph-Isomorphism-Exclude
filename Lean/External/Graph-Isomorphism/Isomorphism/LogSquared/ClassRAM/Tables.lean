module

public import GIReduce.LogSquared.Tables.ShortBase
public import Isomorphism.First.Quartic.Projection.Enumerate
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Filter
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-! # Computing the ordered list of conjugates from permutation tables -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

variable {T : α → Type} [∀ i, Group (T i)] [∀ i, DecidableEq (T i)]
    {n : α → ℕ} {f : ∀ i, T i →* Perm (n i)} {D : ∀ i, Star.Listing (T i)} {B : α → ℕ}

omit [∀ i, DecidableEq (T i)] in
theorem conjugate_rows (hn : Num Γ n) (l : ∀ i, List (T i))
    (w : PermList Γ (fun i => (l i).map (f i))) (x : ∀ i, T i)
    (hx : Scan.Table Γ (fun i => f i (x i))) :
    PermList Γ (fun i => (l i).map fun y => f i (y * x i * y⁻¹)) := by
  let m := fun i => (l i).length
  have r := Atom.Probe.entries (l := l) (f := fun i => ⇑(f i)) w hn
  have u := ((r.mul (Word.liftFin hx m) (hn.liftFin m)).mul (r.inv (hn.liftFin m)) (hn.liftFin m))
  apply Atom.Probe.mapTables _ (w.count.congr fun _ => List.length_map _)
  apply Word.congr u
  intro i
  simp only [map_mul,map_inv]

theorem classes (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i)) (l : ∀ i, List (T i))
    (w : PermList Γ (fun i => (l i).map (f i))) (x : ∀ i, T i)
    (hx : Scan.Table Γ (fun i => f i (x i))) :
    PermList Γ (fun i => (Models.conjugates (l i) (x i)).map (f i)) := by
  apply Word.congr (QuarticProjection.dedup hn (conjugate_rows hn l w x hx))
  intro i
  simp only [Models.conjugates,← List.dedup_map_of_injective (inj i),List.map_map,Function.comp_def]

end GI.LogSquared.Wide.Wire.ClassPlay
end
