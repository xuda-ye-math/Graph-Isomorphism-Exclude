module

public import Isomorphism.LogSquared.MatchRAM.Conjugation

@[expose] public section

/-! # The central list in the last-occurrence order of the scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {d : α → Presentation}

def central (b : Presentation) : List (Central b.G) :=
  let _ := b.table.equal
  centralList b.rows

theorem cover (b : Presentation) (x : Central b.G) : x ∈ central b := by
  let _ := b.table.equal
  exact central_all b.table.all x

theorem conjugations (n : Num Γ (fun i => (d i).n))
    (g : PermList Γ (fun i => (d i).rows.map (d i).act)) :
    PermList Γ (fun i => (d i).rows.map (conjugate (d i))) := by
  let k := fun i => (d i).n
  have e := Atom.Probe.entries (n := k) (l := fun i => (d i).rows)
    (f := fun i => ⇑(d i).act) g n
  have t := element (Γ := Γ.bindFin k) (d := fun z => d z.1) (n.liftFin k)
    (g.liftFin k) (fun z => (d z.1).rows.get z.2) e
  exact Atom.Probe.mapTables (l := fun i => (d i).rows) (n := k)
    (fun i => conjugate (d i)) n t

theorem quotient_rows (n : Num Γ (fun i => (d i).n))
    (g : PermList Γ (fun i => (d i).rows.map (d i).act)) :
    PermList Γ (fun i => (central (d i)).map (projective (d i))) := by
  apply Word.congr (QuarticProjection.dedup n (conjugations (d := d) n g))
  intro i
  let _ := (d i).table.equal
  simp only [central,centralList,← List.dedup_map_of_injective (projective_injective (d i)),
    List.map_map,Function.comp_def]
  rfl

end GI.LogSquared.Wide.Wire.MatchPlay
end
