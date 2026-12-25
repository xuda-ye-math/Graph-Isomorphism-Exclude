module

public import GITheory.Position.Algebra.Layers

@[expose] public section

/-!
# The first quotient of the filtered ring

The coefficient kernel contains the radical by construction. Conversely,
every element of that kernel is nilpotent, since the ambient filtration
terminates. Thus the reduced coefficient algebra is semisimple, even if
the ambient quotient itself is not.
-/

namespace GI.Position.LiftCover

variable {E S R : Type*} [Group E] [Group S] [Ring R] (M : LiftCover E S R)

def total : Subring R where
  carrier := M.layer 0
  zero_mem' := (M.layer 0).zero_mem
  add_mem' := (M.layer 0).add_mem
  neg_mem' := (M.layer 0).neg_mem
  one_mem' := by
    change (1 : R) ∈ M.layer 0
    simpa only [map_one] using M.act_mem 1
  mul_mem' hx hy := M.layer_mul (m := 0) (n := 0) hx hy

def first : Ideal M.total where
  carrier := {x | (x : R) ∈ M.layer 1}
  zero_mem' := (M.layer 1).zero_mem
  add_mem' := (M.layer 1).add_mem
  smul_mem' x _ h := M.layer_mul (m := 0) (n := 1) x.property h

instance first_twoSided : M.first.IsTwoSided where
  mul_mem_of_left x h := M.layer_mul (m := 1) (n := 0) h x.property

abbrev Reduced := M.total ⧸ M.first

def element : E →* M.total where
  toFun g := ⟨M.act g,M.act_mem g⟩
  map_one' := Subtype.ext (map_one M.act)
  map_mul' x y := Subtype.ext (map_mul M.act x y)

def coefficient : M.B →+* M.total where
  toFun b := ⟨(b : R),M.coeff_mem (b := b) (n := 0)
    (by simp [Submodule.pow_zero, Ideal.one_eq_top])⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev π := Ideal.Quotient.mk M.first

def reducedAct := M.π.toMonoidHom.comp M.element
def reducedCoeff := M.π.comp M.coefficient

theorem reduced_kernel [Finite R] : RingHom.ker M.reducedCoeff = Ring.jacobson M.B := by
  refine le_antisymm (Power.radical_of_nil ?_) ?_
  · intro b hb
    have hx : (b : R) ∈ M.layer 1 := (Ideal.Quotient.eq_zero_iff_mem
      (I := M.first) (a := M.coefficient b)).mp hb
    obtain ⟨n,hn⟩ := M.terminal
    refine ⟨n,Subtype.ext ?_⟩
    exact (map_pow M.B.subtype b n).trans (hn _ (M.layer_pow hx n))
  · intro b hb
    apply RingHom.mem_ker.mpr
    apply (Ideal.Quotient.eq_zero_iff_mem (I := M.first) (a := M.coefficient b)).mpr
    exact M.coeff_mem (n := 1) (b := b) (by rw [Submodule.pow_one]; exact hb)

theorem reduced_act_iff (g : E) : M.reducedAct g = 1 ↔ M.act g - 1 ∈ M.layer 1 := by
  change M.π (M.element g) = 1 ↔ _
  rw [← sub_eq_zero, ← map_one M.π, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  rfl

end GI.Position.LiftCover
