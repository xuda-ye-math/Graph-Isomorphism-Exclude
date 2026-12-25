module

public import Isomorphism.LogSquared.CoordinateRAM.PointLight

@[expose] public section

/-! # Read a multiplication as two ranks and a stationary group element -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)
    [Fintype (Whole C c main O)] (D : SlotOrbit (R.blockPerm c main O))


variable (g : R.here c main O)

abbrev checks (z : R.Blocks c main O) (v : R.atBlock c main O z)
    (k m : Fin (localValues R c main O z).length) :=
  let l := localValues R c main O z
  l.get k * R.localRead c main O z v = l.get m

def productCase (a b : C.activeSlots) (s i j : ℕ) (P : Prop) : Prop :=
  (s ≠ 0 → P) ∧ (s = 0 →
    ∃ x y : R.Blocks c main O, a = R.underlying c main O x ∧ b = R.underlying c main O y ∧
      ∃ t : R.atBlock c main O (D.embed (D.kind y)),
        t.val = D.transport x * g * (D.transport y)⁻¹ ∧
        ∃ k m : Fin (localValues R c main O (D.embed (D.kind y))).length,
          k.val = i ∧ m.val = j ∧ (P ↔ checks R c main O _ t k m))

theorem split_product (x y : R.Rows c main O)
    (i : Fin (fiber R c main O D x).length) (j : Fin (fiber R c main O D y).length)
    (h : back R c main O D g x = y) :
    productCase R c main O D g (root R c main O x) (root R c main O y)
      (number R c main O x) i.val j.val
      (atRow R c main O D x i * (R.actual c main O D g).val.base x =
        atRow R c main O D y j) := by
  rcases x with x|⟨b,x⟩
  · rw [back,backward] at h
    subst y
    let z := (R.blockPerm c main O g)⁻¹ x
    refine ⟨fun hn => (hn rfl).elim,fun _ => ⟨x,z,rfl,rfl,
      D.transitions.step _ g z rfl,?_,test_block R c main O D g x z rfl i j⟩⟩
    rw [SlotOrbit.step_val,show R.blockPerm c main O g z = x from
      Equiv.apply_symm_apply _ _]
  · rw [back,marked] at h
    subst y
    exact ⟨fun _ => test_letter R c main O D g _ _ i j,
      fun hz => (Nat.succ_ne_zero _ hz).elim⟩

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
