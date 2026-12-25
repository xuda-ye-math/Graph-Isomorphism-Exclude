module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Probe
public import GIMachine.Quartic.Affine.Nonunit.Embedding

@[expose] public section

/-!
# Obtaining the paired basis

Starting from the ambient matrix basis, evaluate the equations on
every generator. Eliminate in these equations and retain the output
in the original matrix coordinates. A further echelon reduction gives
the ordered basis used in the projection test.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.TwoCopies

namespace Job

variable (x : Job)

abbrev gens := (Coordinates.fromBasis x.ambient).gens
abbrev paired := pairAlgebra x.ρ x.rs x.ts
abbrev basis := pairBasis x.a x.ρ x.c x.rs x.ts
abbrev spanRows := pairRows x.a x.ρ x.c x.rs x.ts
abbrev embed := x.paired.val

theorem embedded : (Coordinates.fromBasis x.basis).gens.map x.embed = x.spanRows := by
  change ((List.finRange x.spanRows.length).map x.basis).map x.embed = x.spanRows
  rw [List.map_map]
  have h : x.embed ∘ x.basis = x.spanRows.get :=
    funext (pairBasis_apply x.a x.ρ x.c x.rs x.ts)
  rw [h,List.map_get_finRange]

end Job

namespace Input

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Input Γ x)
include h

theorem equation_rows :
    Word Γ (fun i => Elimination.rows (x i).equations (x i).gens) := by
  let l := fun i => (x i).gens
  let n := fun i => (l i).length
  have w := Elimination.all_rows (cs := fun i => (x i).tests) (xs := l)
    h.ambient.width h.ambient.basis
  have each := (h.liftFin n).equations (fun z => (l z.1).get z.2) w
  apply (Elimination.map_rows (l := l) (cs := fun i => (x i).equations)
    (fun _ => id) h.ambient.height each).congr
  intro i
  rw [List.map_id]

theorem equation_count : Num Γ (fun i => (x i).equations.length) := by
  have n := (Elimination.count h.source).add (Elimination.count h.target)
  exact (((Num.const Γ 2).mul n).mul h.space_width).congr
    (fun i => (tests_length (x i).ρ (x i).c (x i).rs (x i).ts).symm)

theorem paired_rows :
    Word Γ (fun i => Elimination.rows (x i).tests (x i).spanRows) := by
  have a := h.ambient
  have r := Elimination.kernel_with (fun i => (x i).equations)
    (fun i => (x i).tests) (fun i => (x i).gens)
    a.prime h.equation_count a.width h.equation_rows a.basis
  exact Elimination.echelon (fun i => (x i).tests)
    (fun i => kernelRows (x i).gens (Elimination.tests (x i).equations)) a.prime a.width r

theorem paired_size : Num Γ (fun i => (x i).spanRows.length) :=
  Elimination.count h.paired_rows

theorem embedded :
    Word Γ (fun i => Elimination.rows (x i).tests
      ((Coordinates.fromBasis (x i).basis).gens.map (x i).embed)) :=
  h.paired_rows.congr (fun i => by rw [Job.embedded])

theorem paired : Nonunit.Visible Γ (fun i => (x i).basis) :=
  h.ambient.restrict (fun i => (x i).embed) (fun i => (x i).basis)
    (fun _ => Subtype.val_injective) h.paired_size h.embedded

end Input


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
