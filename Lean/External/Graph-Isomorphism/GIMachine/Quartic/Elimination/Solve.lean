module

public import GIMachine.Quartic.Elimination.Normalize
public import GIMachine.Quartic.Elimination.Result

@[expose] public section

/-!
# Solving visible systems over a prime field

Images of the listed source generators and the target vector suffice
for the equation table. The caller can choose which linear observations
of the answer to recover. The returned option follows the exact pivot
order of the semantic solver, including when the solution is not unique.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {W : α → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module (ZMod (p a)) (W a)]

variable (a : ∀ i, Coordinates (ZMod (p i)) (V i)) (d : ∀ i, Coordinates (ZMod (p i)) (W i))
    (T : ∀ i, V i →ₗ[ZMod (p i)] W i) (b : ∀ i, W i)
    (cs : ∀ i, List (V i →ₗ[ZMod (p i)] ZMod (p i)))
    (hp : Num Γ p) (hc : Num Γ (fun i => (cs i).length))
    (hd : Num Γ (fun i => (d i).tests.length))
    (hx : Word Γ (fun i => rows (cs i) (a i).gens))
    (ht : Word Γ (fun i => rows (d i).tests ((a i).gens.map (T i))))
    (hb : Word Γ (fun i => row (d i).tests (b i)))

include hp ht hb in
theorem equation_word :
    Word Γ (fun i => rows (equations (d i).tests (T i) (b i)) (a i).augmented) := by
  have h0 : Word Γ (fun i => row (equations (d i).tests (T i) (b i)) (1,0)) :=
    (neg_row hp hb).congr fun _ => (equation_start ..).symm
  have h1 : Word Γ (fun i => rows (equations (d i).tests (T i) (b i))
      ((a i).gens.map (LinearMap.inr (ZMod (p i)) (ZMod (p i)) (V i)))) :=
    ht.congr fun _ => (equation_images ..).symm
  exact append_rows (singleton h0) h1

include hp hc hd hx ht hb in
theorem solution_rows :
    Word Γ (fun i => rows (lifted (cs i)) ((a i).solutionRows (d i) (T i) (b i))) := by
  have h := kernel_with (fun i => equations (d i).tests (T i) (b i))
    (fun i => lifted (cs i)) (fun i => (a i).augmented) hp
    (hd.congr fun _ => (equations_length ..).symm)
    ((hc.add (Num.const _ 1)).congr fun _ => (lifted_length _).symm)
    (equation_word a d T b hp ht hb) (augmented_word hp hc hx)
  exact h.congr fun i => congrArg (rows (lifted (cs i))) (solution_table (T i) (b i) (a i) (d i))

include hp hc hd hx ht hb in
theorem solve_with :
    Word Γ (fun i => result (cs i) ((a i).solve (d i) (T i) (b i))) :=
  normalize hp hc (solution_rows a d T b cs hp hc hd hx ht hb)

theorem solve (hp : Num Γ p) (ha : Num Γ (fun i => (a i).tests.length))
    (hd : Num Γ (fun i => (d i).tests.length))
    (hx : Word Γ (fun i => rows (a i).tests (a i).gens))
    (ht : Word Γ (fun i => rows (d i).tests ((a i).gens.map (T i))))
    (hb : Word Γ (fun i => row (d i).tests (b i))) :
    Word Γ (fun i => result (a i).tests ((a i).solve (d i) (T i) (b i))) :=
  solve_with a d T b (fun i => (a i).tests) hp ha hd hx ht hb

end GI.RAM.Quartic.Elimination
