module

public import GIE.Factors.Rule

@[expose] public section

/-! # The numbered branch below the sparse order threshold -/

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

variable {q : Gap} {a : ℕ}
def below (h : ¬q.comm) (a : ℕ) :=
  (seed h).order ≤ q.scale ^ GI.Simple.sparseExponent a 0

theorem check_order (h : ∀ i, ¬(e i).comm) (w : Ready Γ e) (a : ℕ) :
    Truth Γ (fun i => below (h i) a) :=
  Direct.Coordinate.test a (job w.toGiven h) (selected (job w.toGiven h)) w.budget

open scoped Classical
theorem little_images (h : ∀ i, ¬(e i).comm) (w : Ready Γ e) (v : ∀ i, below (h i) a) :
    Num Γ (fun i => (little (h i)).u) ∧
    Images (e := e) Γ (fun i => (little (h i)).a) := by
  have t := job w.toGiven h
  have s := selected t
  have z := Direct.Coordinate.order (a := a) t s w.budget v
  refine ⟨?_,?_⟩
  · exact s.count.mul z
  · exact assemble (h := h) (u := fun i => (seed (h i)).order)
      (f := fun i => Direct.Coordinate.numbered (seed (h i))) w.toGiven z
      (readable_numbered t s z)
      (fun i => Chart.points (seed (h i)).split (elements (seed (h i)).number))
      (fun i => small_realizes (h i))

theorem small_case {ι : Type} (p : ι → Gap)
    (h : ∀ i, ¬(p i).comm) (v : ∀ i, below (h i) a) : Solves p := by
  have d : Presented p (fun i => little (h i)) :=
    fun g w => little_images (fun i => h (g i)) w (fun i => v (g i))
  exact Presented.finish d (fun i => little_split (h i))

end GIE.Descent.Gap
