module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformLinear

@[expose] public section

/-!
# Reading the kernel and the two witness units in native corner coordinates
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

attribute [local irreducible] vertexNum

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

namespace Seen

variable (h : Seen Γ r) (x y : ∀ i, Vertex (r i).q.P (r i).q.R)
    (hx : ∀ i, x i = (r i).v) (hy : ∀ i, y i = (r i).u)

include h hx hy

theorem atEqualizer :
    Subbasis Γ (fun i => (qVBasis (r i).q (x i)).2)
      (fun i => ((r i).D.equalizer (r i).n (x i) (y i)).toSubmodule) := by
  have ex := funext hx
  have ey := funext hy
  subst x y
  exact h.equalizer

theorem atUnit (t : Bool) (g : ∀ i, (r i).a.G)
    (hg : Scan.Table Γ (fun i => (r i).q.u (g i)))
    (u : ∀ i, (Corner (x i).2)ˣ)
    (hu : ∀ i, pairFind (r i).N (r i).D (r i).n (x i) (y i)
      (qVBasis (r i).q (x i)).2 t (g i) = some (u i)) :
    Word Γ (fun i => vector (qVBasis (r i).q (x i)).2 (u i).val) := by
  refine value ?_ u hu
  have ex := funext hx
  have ey := funext hy
  subst x y
  exact h.test t g hg

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
