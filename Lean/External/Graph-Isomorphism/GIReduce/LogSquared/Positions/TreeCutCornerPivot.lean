module

public import GIReduce.LogSquared.Positions.TreeCutCornerAtom
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Primitive idempotents and their scalar multiples
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
variable {J : Type} [DecidableEq J] (b : J → RingFrame F)

structure Pivot (f : RingFrame F) where
  z : cols f
  t : cov f
  pair : t z = 1

theorem has_pivot (f : RingFrame F) : Nonempty (Pivot f) := by
  have _ : Nontrivial (cols f) := f.positive
  obtain ⟨z,hz⟩ := exists_ne (0 : cols f)
  obtain ⟨t,ht⟩ := Module.Projective.exists_dual_eq_one f.E hz
  exact ⟨⟨z,t,ht⟩⟩

variable (s : ∀ i, Pivot (b i)) (i : J)

def pin (r : (b i).E) := atom b i (r • (s i).z) (s i).t

theorem pin_one : pin b s i 1 = atom b i (s i).z (s i).t := by rw [pin,one_smul]

theorem pin_atom (r : (b i).E) (x : cols (b i)) :
    pin b s i r * atom b i x (s i).t = atom b i (r • x) (s i).t := by
  rw [pin,atom_mul,map_smul,(s i).pair,smul_eq_mul,mul_one]

theorem pin_mul (r u : (b i).E) :
    pin b s i r * pin b s i u = pin b s i (r*u) := by
  change pin b s i r * atom b i (u • (s i).z) (s i).t = atom b i ((r*u) • (s i).z) (s i).t
  rw [pin_atom,mul_smul]

theorem pin_add (r u : (b i).E) :
    pin b s i (r+u) = pin b s i r + pin b s i u := by
  rw [pin,add_smul,atom_add]
  rfl

end Cut

end Mixed
end GI.LogSquared.Positions
end

