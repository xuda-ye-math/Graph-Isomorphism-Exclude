module

public import Isomorphism.Quartic.Affine.Advance.Shape
public import Isomorphism.Quartic.Affine.Recognize.Coordinates
public import GIMachine.Quartic.Affine.Advance.Finish
public import GIMachine.Quartic.Affine.Advance.Retain

@[expose] public section

/-!
# Perfect factors in the natural chart

The two natural branches have the same numbered quotient. Build that
table once. The retention threshold then selects just the corresponding
letter packet, leaving the kernel computation unchanged.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace PerfectCase.Given

variable {α : Type} {Γ : Context α} {k a : ℕ} {e : α → PerfectCase k}
    (h : Given Γ a e) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)
include h

theorem recognized (hl : ∀ i, ¬(e i).small a) :
    Word Γ (fun i => advanceCode (e i).u ((e i).step H)) := by
  let w := fun i => (e i).L.w
  let j := fun i => (e i).factor
  let A := fun i => (e i).step H
  let t := fun i => (e i).natural H (hl i)
  let f := fun i => (w i).coordinates (j i) (t i).letters
  let C := fun i => (e i).L.keep (j i) (t i)
  have large := fun i => (w i).large_order (j i) (H (e i).d) (lt_of_not_ge (hl i))
  have hn : Num Γ (fun i => (t i).n) := h.seed.recognize_size h.parameter h.seed.factorGens large
  have ht := h.seed.rows
  have hc : Word Γ (fun i => (e i).outputRows (t i).letters) :=
    h.seed.recognize_coordinates h.parameter large
  have shape := fun i => (e i).natural_shape H (hl i)
  have size : Num Γ (fun i => (A i).quotient.size) :=
    (ht.add (ht.mul hn)).congr fun i => (shape i).1.symm
  have hf : PermList Γ (fun i => (e i).M.gens.map (A i).quotient.map) :=
    hc.congr fun i => (shape i).2.1.symm
  have keep := Retained.pack h.data (fun i => (e i).view) C f hn ht
    (fun i => by have := (t i).large; omega) (fun _ => rfl) h.seed.hi hc
  have skip := skipCover (Γ := Γ) (M := fun i => (e i).M) (u := fun i => (e i).u)
    (fun i => (e i).K)
  have limit := Cap.fixed_power (Atom.Prime.divide hn (Num.const _ 5)) 2
  refine Advanced.write (A := A) ⟨nextRows h.data (fun i => (e i).view)
    (fun i => (e i).K) A h.gens size hf,size,hf,Covered.read ?_⟩
  apply (Word.iteLe h.cutoff limit keep.write skip.write).congr
  intro i
  dsimp only [A]
  by_cases hb : (e i).kept H (hl i)
  · rw [(shape i).2.2.1 hb]
    exact ite_eq_left hb
  · rw [(shape i).2.2.2 hb]
    exact ite_eq_right hb

end PerfectCase.Given
end GI.RAM.First.Quartic.Inflation.Affine.Principal
