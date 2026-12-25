module

public import GIE.Factors.Input
public import GIMachine.First.Direct.Coordinate.Wire

@[expose] public section

/-! # Rendering factor actions on all original generators -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}
open GI.RAM.First.Affine.Chart
open GIE.Tuples (Tuple rename)
variable {u : α → ℕ}
open GI.Tables GI.Tables.Fixed.Joint GI.Tables.Label GI.Tables.Label.Columns
open GI.RAM.First.Direct.Coordinate

abbrev sectionOf {q : Gap} (h : ¬q.comm) := (q.product h).job
abbrev seed {q : Gap} (h : ¬q.comm) := (sectionOf h).seed

theorem member {q : Gap} (h : ¬q.comm) (g : q.R) : g ∈ (sectionOf h).acting := by
  have : Subsingleton (Fin (sectionOf h).orbits.count) := by rw [sectionOf,single]; infer_instance
  exact Subsingleton.elim _ _

variable {h : ∀ i, ¬(e i).comm}

theorem assemble (w : Given Γ e)
    {f : ∀ i, Rule (seed (h i)) (u i)}
    (hu : Num Γ u) (hf : Readable Γ f)
    (ρ : ∀ i, RightAction (e i).R (Fin ((seed (h i)).reps.length * u i)))
    (he : ∀ i, Realizes (seed (h i)) (f i) ((ρ i).comap (sectionOf (h i)).acting.subtype)) :
    Images (e := e) Γ (fun i => (ρ i).toPerm) := by
  let n i := (e i).cover.generators.length
  let g (y : Pos n) : (e y.1).R := (e y.1).cover.generators.get y.2
  let k (y : Pos n) : (sectionOf (h y.1)).acting := ⟨g y,member _ _⟩
  have t := job w h
  have a := Direct.Coordinate.action t (selected t) hu hf
    (fun i => (ρ i).comap (sectionOf (h i)).acting.subtype) he
  have b := mapped_entry (fun i => (e i).cover.generators) (fun i => (e i).R.subtype)
    w.cover.gens w.degree
  have c : Num Γ n := w.cover.gens.count.congr fun _ => List.length_map _
  exact Atom.Probe.mapTables (l := fun i => (e i).cover.generators)
    (fun i => (ρ i).toPerm) c (a n k b)

theorem order_word {j : ∀ i, Fin (m i)} (hu : Num Γ u) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Tuples.arg (orderBlock (j i) (1 : Perm (Fin (u i))))) := by
  have h := Wire.Records.tabulate (A := fun i => Fin (m i * u i)) (m := u)
    (f := fun _ => Tuples.letter) (fun i x => tag (j i) x)
    hu ((Num.finIndex Γ u).add ((hu.liftFin u).mul (hj.liftFin u))).put
  exact Word.congr h fun i => by simp [Tuples.arg,orderBlock,List.ofFn_eq_map]

end GIE.Descent.Gap
