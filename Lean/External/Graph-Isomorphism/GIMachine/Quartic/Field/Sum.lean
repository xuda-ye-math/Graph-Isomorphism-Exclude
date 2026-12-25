module

public import GIMachine.Quartic.Field.Inverse
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Bounded sums and dot products

First sum the canonical representatives, then reduce once modulo the
input prime. This remains polynomial in the unary parameters and also
handles empty vectors.
-/

namespace GI.RAM.Quartic.Coeff

open Formula

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {x y : ∀ a, Fin (n a) → ZMod (p a)}

theorem sum (hp : Num Γ p) (hn : Num Γ n)
    (hx : Coeff (Γ.bindFin n) (fun z => x z.1 z.2)) :
    Coeff Γ (fun a => ∑ i, x a i) := by
  have h := hn.sumFin (f := fun a i => (x a i).val) hx.num
  apply (cast h hp).congr
  intro a
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => ZMod.natCast_zmod_val _

theorem dot (hp : Num Γ p) (hn : Num Γ n)
    (hx : Coeff (Γ.bindFin n) (fun z => x z.1 z.2))
    (hy : Coeff (Γ.bindFin n) (fun z => y z.1 z.2)) :
    Coeff Γ (fun a => dotProduct (x a) (y a)) :=
  sum hp hn (x := fun a i => x a i * y a i) (hx.mul hy (hp.liftFin n))

theorem sum_range (hp : Num Γ p) (hn : Num Γ n)
    {f : ∀ a, ℕ → ZMod (p a)} (h : Coeff Γ.bind (fun z => f z.1 z.2)) :
    Coeff Γ (fun a => ∑ i ∈ Finset.range (n a), f a i) := by
  have hs := Num.sum' hn h.num
  apply (cast hs hp).congr
  intro a
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => ZMod.natCast_zmod_val _

end GI.RAM.Quartic.Coeff
