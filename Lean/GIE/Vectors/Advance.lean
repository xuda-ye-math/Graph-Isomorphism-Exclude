module

public import GIE.Vectors.Selected

@[expose] public section

/-! # Paying for the next kernel and the query on the simple image -/

noncomputable section
namespace GIE.Vectors.Query

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.FiniteAlgebra GI.LogSquared.ModuleTest GIE.Machine

variable {α : Type} {Γ : Context α} {z : α → Query}

namespace Read

variable (h : Read Γ z) (r : ∀ i, (z i).Screen) (hr : Word Γ (fun i => (r i).code))
    (u : ∀ i, (r i).U ≠ ⊥)
include h hr u

theorem cut :
    Word Γ (fun i => Elimination.row (z i).N.coords.endomorphisms.tests
      ((r i).chosen (u i)).cut) :=
  h.select (fun i => (r i).focus (u i)) (h.focus r hr u) (fun i => (r i).chosen (u i))

theorem request : Word Γ (fun i => ((r i).request (u i)).input) := by
  let f := fun i => (r i).focus (u i)
  have pack := h.restriction f (h.focus r hr u)
  let T := fun i => ((r i).chosen (u i)).cut
  have t := h.cut r hr u
  have x := h.data.endEval T (fun i => (z i).source) t h.source
  have y := h.data.endEval T (fun i => (z i).target) t h.target
  apply Simple.Read.write
  refine ⟨h.degree, pack,?_,?_⟩
  · exact x.congr fun i => (Affine.Change.inside_row (z i).N.coords (f i).rows
      ⟨_,((r i).chosen (u i)).into (z i).source⟩).symm
  · exact y.congr fun i => (Affine.Change.inside_row (z i).N.coords (f i).rows
      ⟨_,((r i).chosen (u i)).into (z i).target⟩).symm

theorem next : Word Γ (fun i => ((r i).next (u i)).code) := by
  let l := fun i => (r i).rows
  let n := fun i => (l i).length
  let T := fun i => ((r i).chosen (u i)).cut
  let f := fun i => (r i).tests (u i)
  have ha := Elimination.all_rows (xs := l) h.data.width hr
  have ht := (h.data.liftFin n).endEval (fun b => T b.1) (fun b => (l b.1).get b.2)
    ((h.cut r hr u).liftFin n) ha
  have hw := Elimination.map_rows (l := l) (cs := fun i => (z i).N.coords.tests)
    (fun i => T i) (Elimination.count (xs := l) hr) ht
  have hv : Word Γ (fun i => Elimination.rows (f i) (l i)) := by
    apply hw.congr
    intro i
    apply congrArg Codec.nat.list.list.put
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Elimination.values,Screen.tests,f,T,List.map_map,Function.comp_def,LinearMap.comp_apply]
  have hc : Num Γ (fun i => (f i).length) :=
    h.data.width.congr fun _ => (List.length_map _).symm
  exact Elimination.kernel_with f (fun i => (z i).N.coords.tests) l h.data.prime
    hc h.data.width hv hr

end Read

end GIE.Vectors.Query
