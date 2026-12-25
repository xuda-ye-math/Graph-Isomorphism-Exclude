module

public import Isomorphism.Quartic.Affine.Advance.Shape
public import GIMachine.Quartic.Affine.Advance.Finish
public import GIMachine.Quartic.Affine.Seed.Generators
public import GIMachine.Quartic.Affine.Seed.Coordinates
public import GIMachine.Quartic.Affine.Nonprincipal.Embedding

@[expose] public section

/-!
# Perfect factors in the regular chart

Use the exact order computed by the capped traversal. This determines
the local degree and the order of every local automorphism table.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace PerfectCase.Given

variable {α : Type} {Γ : Context α} {k a : ℕ} {e : α → PerfectCase k}
    (h : Given Γ a e) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)
include h

theorem small_bit : Num Γ (fun i => bit ((e i).small a)) :=
  h.seed.order_test (fun i => (e i).factor) h.seed.factorGens h.cap

theorem regular (hs : ∀ i, (e i).small a) :
    Word Γ (fun i => advanceCode (e i).u ((e i).step H)) := by
  let w := fun i => (e i).L.w
  let j := fun i => (e i).factor
  let A := fun i => (e i).step H
  have ho := h.seed.order j h.seed.factorGens h.cap hs
  have hcoord : Word Γ (fun i => (e i).outputRows ((w i).smallEmbedding (j i))) := by
    apply h.seed.coordinates (n := fun i => (w i).order (j i))
      (fun i => (w i).smallEmbedding (j i)) ho
    intro β Δ f r hr g hg
    let s := h.seed.pull (Δ := Δ) f r hr
    exact s.smallEmbedding (fun z => j (f z)) s.factorGens (ho.pull f r hr) g hg
  have ht := h.seed.rows
  have shape := fun i => (e i).regular_shape H (hs i)
  have hn : Num Γ (fun i => (A i).quotient.size) :=
    (ht.add (ht.mul ho)).congr fun i => (shape i).1.symm
  have hf : PermList Γ (fun i => (e i).M.gens.map (A i).quotient.map) :=
    hcoord.congr fun i => (shape i).2.1.symm
  exact skipped h.data (fun i => (e i).view) A h.gens hn hf (fun i => (shape i).2.2)

end PerfectCase.Given
end GI.RAM.First.Quartic.Inflation.Affine.Principal
