module

public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Source
public import Isomorphism.Quartic.Graph.Witness

@[expose] public section

/-!
# One graph program from a prepared traversal and two ordinary blocks

The three blocks determine the graph witness. Its proof uses the active
linear and orbit algorithms at every internal degree. It supplies the
same program for the unrestricted quartic price, the integer degree
window and the asymptotic fourth-root logarithmic window.
-/

noncomputable section

namespace GI.Quartic.Model

open GI.Faithful.Ordinary Filter Asymptotics

def program (m : ℕ) (r : Tables.Rates) (prepared first second : RAM.Block) : RAM.Program :=
  Table.preparedProgram m r prepared (Large.blocks m first second)

/-- The program is a fixed input to the statement. The three constants
precede every order, degree, row presentation and degree family. -/
def HasWindow (p : RAM.Program) : Prop :=
  ∃ C a b : ℕ, 0 < C ∧
    (∀ n d, OnOrder p n d (QuarticBudget C a b n d)) ∧
    (∀ K n d : ℕ, d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)) →
      OnOrder p n d (C * (n + 2) ^ (2 * (a * K) + b))) ∧
    ∀ D : ℕ → ℕ, (fun n => (D n : ℝ)) =O[atTop]
      (fun n => (Real.logb 2 (n + 2 : ℝ)) ^ (1 / 4 : ℝ)) →
      ∃ e : ℕ, ∀ᶠ n in atTop, OnOrder p n (D n) (C * (n + 2) ^ e)

theorem HasWindow.uniform {p : RAM.Program} (h : HasWindow p) : UniformQuarticGI := by
  obtain ⟨C, a, b, hC, run, _⟩ := h
  exact ⟨p, C, a, b, hC, run⟩

theorem HasWindow.polynomial {p : RAM.Program} (h : HasWindow p) : QuarticPolynomialWindow :=
  ⟨p, h⟩

variable {base : Frame.Raised.Plan} {k m : ℕ} {r : Tables.Rates}
    (main : GI.CFSG.Factors) (A : Active base k) (e : ℕ)
    (hm : 65 ≤ m) (X : Table.PreparedBlock 40 m r)
    (F : Large.FirstBlock m (first main A e)) (R : Large.SecondBlock m (second main A e))

include hm in
theorem window : HasWindow (program m r X.code F.code R.code) := by
  obtain ⟨hC, full, integer⟩ := Table.prepared_bound r hm X (source main A e F R) 0
    (correct main A e) (priced main A e)
  exact ⟨_, _, _, hC, full, integer, polynomial_family full⟩

include hm X F R in
theorem uniform : UniformQuarticGI :=
  Table.uniform_of_prepared r hm X (source main A e F R) 0 (correct main A e) (priced main A e)

/-- The controller, first traversal and large source fit the fixed
register convention at the lower endpoint of the reserve bound. -/
theorem fixed_window (X : Table.PreparedBlock 40 65 r)
    (F : Large.FirstBlock 65 (first main A e)) (R : Large.SecondBlock 65 (second main A e)) :
    HasWindow (program 65 r X.code F.code R.code) :=
  window main A e le_rfl X F R

end GI.Quartic.Model
