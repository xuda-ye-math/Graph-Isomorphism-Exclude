module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Link

@[expose] public section

/-!
# The linear action on the family of operator tests

Read the argument at a destination by applying the corrected
pullback of the inverse label. A separate fixed coordinate will
witness unitality of both operators.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot
open GI.FiniteAlgebra

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center} {N : Subgroup G} {k : ℕ}

namespace Fiber

variable (T : Fiber A i N k) (B : Pencils A s)

local notation "K" => Subalgebra.center F (Corner i)


scoped instance blockAdd {L C : Type} [Field L] [Ring C] [Algebra L C]
    (V : Submodule (Subalgebra.center L C) C) : AddCommGroup V :=
  Submodule.addCommGroup V

def reverse (g : N) (t : (∀ j, T.block B j)) : (∀ j, T.block B j) :=
  fun j => ⟨T.link (g := g) (j := j) rfl (t (T.action.act j g)).val,
    (T.link_mem B rfl _).mp (t _).property⟩

theorem reverse_read {j l : Fin k} {g : N} (e : T.action.act j g = l) (t : (∀ j, T.block B j)) :
    (T.reverse B g t j).val = T.link e (t l).val := by
  subst l
  rfl

theorem reverse_one (t : (∀ j, T.block B j)) : T.reverse B 1 t = t := by
  funext j
  exact Subtype.ext ((T.reverse_read B (T.action.act_one j) t).trans (T.link_one B j (t j)))

theorem reverse_mul (g h : N) (t : (∀ j, T.block B j)) :
    T.reverse B (g * h) t = T.reverse B g (T.reverse B h t) := by
  funext j
  apply Subtype.ext
  have e : T.action.act j g = T.action.act j g := rfl
  have a : T.action.act (T.action.act j g) h = T.action.act (T.action.act j g) h := rfl
  rw [T.reverse_read B (chain e a), T.link_mul B e a, T.reverse_read B e, T.reverse_read B a]

theorem reverse_add (g : N) (t v : (∀ j, T.block B j)) :
    T.reverse B g (t + v) = T.reverse B g t + T.reverse B g v := by
  funext j
  exact Subtype.ext (map_add (T.link (j := j) (g := g) rfl) _ _)

theorem reverse_smul (g : N) (r : F) (t : (∀ j, T.block B j)) :
    T.reverse B g (r • t) = r • T.reverse B g t := by
  funext j
  exact Subtype.ext (map_smul (T.link (j := j) (g := g) rfl) _ _)

variable [IsSimpleRing (Corner i)] (fix : N ≤ fieldStab (vertex P R d).motion i)

def linear (g : N) : T.Space B →ₗ[K] T.Space B where
  toFun t := (t.1, T.reverse B g⁻¹ t.2)
  map_add' t v := Prod.ext rfl (T.reverse_add B _ t.2 v.2)
  map_smul' r _ := Prod.ext rfl (funext fun j =>
    Subtype.ext (T.link_smul fix (j := j) (g := g⁻¹) rfl r _))

def turn : LinearRight K N (T.Space B) where
  act := T.linear B fix
  act_one t := Prod.ext rfl (by
    change T.reverse B (1 : N)⁻¹ t.2 = t.2
    rw [inv_one, T.reverse_one])
  act_mul g h t := Prod.ext rfl (by
    change T.reverse B (g * h)⁻¹ t.2 = T.reverse B h⁻¹ (T.reverse B g⁻¹ t.2)
    rw [mul_inv_rev, T.reverse_mul])

theorem turn_read (g : N) (t : T.Space B) (j : Fin k) :
    ((T.turn B fix).act g t).2 j =
      T.reverse B g⁻¹ t.2 j := rfl

theorem turn_link (g : N) (t : T.Space B) (j : Fin k) :
    T.link (j := j) (g := g) rfl (((T.turn B fix).act g t).2 (T.action.act j g)).val =
      (t.2 j).val := by
  have eq : T.reverse B g ((T.turn B fix).act g t).2 = t.2 := by
    change T.reverse B g (T.reverse B g⁻¹ t.2) = t.2
    rw [← T.reverse_mul, mul_inv_cancel, T.reverse_one]
  exact congrArg (fun f : (∀ j, T.block B j) => (f j).val) eq

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
