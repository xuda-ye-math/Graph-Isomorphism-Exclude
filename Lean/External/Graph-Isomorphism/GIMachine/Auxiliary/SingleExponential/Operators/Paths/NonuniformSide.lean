module

public import GIMachine.Auxiliary.SingleExponential.Operators.Paths.Plane

@[expose] public section

/-!
# One-sided multiplication inside a cell

A block is evaluated by an ordinary ambient multiplier that preserves
the indicated one-sided ideal. The right-hand convention reverses the
linear operator, so its matrix uses transposed indices.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Position.Batches GI.RAM.Auxiliary.SingleExponential.Components
open Endpoints Ideals Aggregate Module MulOpposite

noncomputable section

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W]

def applyOn (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (d : Hand) (w : A) : A →ₗ[ZMod p] A :=
  if d = .right then LinearMap.mulRight _ w else LinearMap.mulLeft _ w

variable (P R : Family (ZMod p) G W) (v : Vertex P R)

theorem side_kernel :
    SideSpace P R v = LinearMap.ker (applyOn p v.1 v.2.val.val - LinearMap.id) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  rcases v with ⟨_ | _, _⟩ <;> rfl

def linear : SideAlg (ZMod p) P R v → End (ZMod p) (SideSpace P R v) := by
  rcases v with ⟨_ | _, _⟩
  · exact fun x => x.unop
  · exact id

def Represents (T : SideAlg (ZMod p) P R v) (w : W) : Prop :=
  ∀ x, (linear P R v T x).val = applyOn p v.1 w x.val

theorem represents_zero : Represents P R v 0 0 := by
  rcases v with ⟨_ | _, _⟩
  · exact fun _ => (mul_zero _).symm
  · exact fun _ => (zero_mul _).symm

theorem represents_one : Represents P R v 1 1 := by
  rcases v with ⟨_ | _, _⟩
  · exact fun _ => (mul_one _).symm
  · exact fun _ => (one_mul _).symm

theorem represents_act (c : Corner v.2) :
    Represents P R v (sideAct P R v c) c.val.val := by
  rcases v with ⟨_ | _, _⟩ <;> exact fun _ => rfl

theorem represents_lift [Finite W] {g : G} (h : (vertex P R v.1).labels.act v.2 g = v.2) :
    Represents P R v (sideLift P R v h).val ((vertex P R v.1).lift g).val := by
  rcases v with ⟨_ | _, _⟩ <;> exact fun _ => rfl

theorem Represents.mul {T U : SideAlg (ZMod p) P R v} {x y : W}
    (h : Represents P R v T x) (k : Represents P R v U y) :
    Represents P R v (T * U) (x * y) := by
  rcases v with ⟨d, e⟩
  cases d
  · intro z
    change (U.unop (T.unop z)).val = z.val * (x * y)
    exact (k (T.unop z)).trans ((congrArg (· * y) (h z)).trans (mul_assoc ..))
  · intro z
    exact (h (linear P R ⟨.left,e⟩ U z)).trans ((congrArg (x * ·) (k z)).trans (mul_assoc ..).symm)

theorem side_entry {m : ℕ} (b : Basis (Fin m) (ZMod p) (SideSpace P R v))
    (T : SideAlg (ZMod p) P R v) (i j : Fin m) :
    sideMatrixEquiv P R b T i j =
      b.repr (linear P R v T (b (if v.1 = .right then i else j)))
        (if v.1 = .right then j else i) := by
  rcases v with ⟨_ | _, _⟩
  · exact LinearMap.toMatrixAlgEquiv_apply b T.unop j i
  · exact LinearMap.toMatrixAlgEquiv_apply b T i j

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
