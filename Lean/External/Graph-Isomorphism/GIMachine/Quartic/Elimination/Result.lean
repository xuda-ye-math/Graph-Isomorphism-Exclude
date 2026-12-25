module

public import GIMachine.Quartic.Elimination.Step
public import GIReduce.Algebra.Finite.Scalar.Closure

@[expose] public section

/-!
# Public elimination formulas

The public input can have redundant generators or redundant and empty
probe families. No spanning or separation assumption is necessary for
the exact output. For separating coordinates the number of returned
pivot rows is the dimension of the span.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]

variable (cs ds : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))) (xs : ∀ a, List (V a))
    (hp : Num Γ p) (hc : Num Γ (fun a => (cs a).length))
    (hd : Num Γ (fun a => (ds a).length))
    (hx : Word Γ (fun a => rows (cs a) (xs a)))
    (hy : Word Γ (fun a => rows (ds a) (xs a)))

include hp hc hd hx hy in
theorem echelon_with : Word Γ (fun a => rows (ds a) (FiniteAlgebra.echelon (xs a) (cs a))) :=
  (read_frame (iterate hp hc hd hx hy)).2.2

include hp hc hd hx hy in
theorem kernel_with : Word Γ (fun a => rows (ds a) (kernelRows (xs a) (tests (cs a)))) :=
  (read_frame (iterate hp hc hd hx hy)).2.1

include hp hc hx in
theorem echelon : Word Γ (fun a => rows (cs a) (FiniteAlgebra.echelon (xs a) (cs a))) :=
  echelon_with cs cs xs hp hc hc hx hx

include hp hc hx in
theorem kernel : Word Γ (fun a => rows (cs a) (kernelRows (xs a) (tests (cs a)))) :=
  kernel_with cs cs xs hp hc hc hx hx

include hp hc hx in
theorem rank : Num Γ (fun a => (FiniteAlgebra.echelon (xs a) (cs a)).length) :=
  count (echelon cs xs hp hc hx)

theorem dimension (a : ∀ i, Coordinates (ZMod (p i)) (V i)) (hp : Num Γ p)
    (hc : Num Γ (fun i => (a i).tests.length))
    (hx : Word Γ (fun i => rows (a i).tests (xs i))) :
    Num Γ (fun i => Module.finrank (ZMod (p i)) (rowSpan (ZMod (p i)) (xs i))) :=
  (rank (fun i => (a i).tests) xs hp hc hx).congr fun i => (a i).echelon_dimension (xs i)

end GI.RAM.Quartic.Elimination
