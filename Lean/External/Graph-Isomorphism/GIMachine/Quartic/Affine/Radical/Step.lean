module

public import GIMachine.Quartic.Affine.Radical.Regular
public import GIMachine.Quartic.Elimination.Result

@[expose] public section

/-!
# One stage of the radical filter

The first table holds the determinant probes on the current rows.
The second holds actual coordinates of the same rows. Elimination
applies identical pivot operations to both tables and keeps the
coordinate table for the next round.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Module Formula GI.FiniteAlgebra

variable {α : Type} {Γ : Context α} {p n j : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a))

set_option maxHeartbeats 600000 in
theorem equation_row (x : ∀ a, A a) (hp : Num Γ p) (hn : Num Γ n) (hj : Num Γ j)
    (ht : Word Γ (fun a => table (b a)))
    (hx : Word Γ (fun a => Elimination.row (basisTests (b a)) (x a)))
    (hm : ∀ a, x a ∈ current (b a) (j a)) :
    Word Γ (fun a => Elimination.row (equations (b a) (j a)) (x a)) := by
  have h := test_value (Γ := Γ.bindFin n) (p := fun z => p z.1) (n := fun z => n z.1)
    (A := fun z => A z.1) (fun z => b z.1) (fun z => x z.1)
    (hp.liftFin n) (hn.liftFin n) (hj.liftFin n) (ht.liftFin n) (hx.liftFin n)
    Sigma.snd (Num.finIndex Γ n)
  have he : Coeff (Γ.bindFin n) (fun z => probe (b z.1) (j z.1) z.2 (x z.1)) :=
    h.congr fun z => (probe_eval _ _ _ _ (row_mem (hm z.1))).symm
  apply (collect Codec.nat (f := fun a i => (probe (b a) (j a) i (x a)).val) hn he.put).congr
  intro a
  simp only [Elimination.row, Elimination.values, equations, List.map_map, Function.comp_def]

set_option maxHeartbeats 600000 in
theorem equation_rows (hp : Num Γ p) (hn : Num Γ n) (hj : Num Γ j)
    (ht : Word Γ (fun a => table (b a)))
    (hx : Word Γ (fun a => Elimination.rows (basisTests (b a)) (current (b a) (j a)))) :
    Word Γ (fun a => Elimination.rows (equations (b a) (j a)) (current (b a) (j a))) := by
  let xs := fun a => current (b a) (j a)
  let m := fun a => (xs a).length
  have hc : Num Γ (fun a => (basisTests (b a)).length) :=
    hn.congr fun a => (basisTests_length (b a)).symm
  have hh := Elimination.all_rows hc hx
  have he := equation_row (Γ := Γ.bindFin m) (p := fun z => p z.1) (n := fun z => n z.1)
    (A := fun z => A z.1) (fun z => b z.1) (fun z => (xs z.1).get z.2)
    (hp.liftFin m) (hn.liftFin m) (hj.liftFin m) (ht.liftFin m) hh
    (fun z => List.get_mem _ _)
  exact Coeff.write_matrix (p := p) (xs := xs) (cs := fun a => equations (b a) (j a))
    (f := fun _ x c => c x) (Elimination.count hx) he

theorem step (hp : Num Γ p) (hn : Num Γ n) (hj : Num Γ j)
    (ht : Word Γ (fun a => table (b a)))
    (hx : Word Γ (fun a => Elimination.rows (basisTests (b a)) (current (b a) (j a)))) :
    Word Γ (fun a => Elimination.rows (basisTests (b a)) (current (b a) (j a+1))) := by
  have hc : Num Γ (fun a => (equations (b a) (j a)).length) :=
    hn.congr fun a => (equations_length (b a) (j a)).symm
  have hd : Num Γ (fun a => (basisTests (b a)).length) :=
    hn.congr fun a => (basisTests_length (b a)).symm
  have he := equation_rows b hp hn hj ht hx
  apply (Elimination.kernel_with _ _ _ hp hc hd he hx).congr
  intro a
  rw [equations_kernel]

end GI.RAM.Quartic.Affine.Radical
