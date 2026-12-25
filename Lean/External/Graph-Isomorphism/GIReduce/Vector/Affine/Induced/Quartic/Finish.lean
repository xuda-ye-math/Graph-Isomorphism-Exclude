module

public import GIReduce.Vector.Affine.Induced.Quartic.Grid
public import GIReduce.Vector.Affine.Induced.Power

@[expose] public section

/-!
# Structural bounds for the ordered projective grid

Each representative in a cell costs one local image request.
The short call and scalar restart are the original procedures.
Bit costs for realizing a local image request are separate.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Images

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful
open GI.Faithful.Inflated GI.Tables GI.Vector.Affine.Price

variable (A : Images) {p d a R i N : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0,0} p P d} (C : M.Chain a R) (v w : M.V)

def requests :=
  ∑ j : C.last.Row, ∑ k : C.last.Row,
    (A.result C.packed.packet.cover (C.last.row v j) (C.last.row w k)).work

theorem requests_le :
    A.requests C v w ≤ M.dimension^2 * C.packed.packet.cover.index := by
  have h (j k : C.last.Row) :
      (A.result C.packed.packet.cover (C.last.row v j) (C.last.row w k)).work ≤
      C.packed.packet.cover.index := by
    simpa only [mul_one,zero_add,add_zero] using
      (A.result C.packed.packet.cover (C.last.row v j) (C.last.row w k)).bound
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left C.last.bound 2))
  simpa [requests,Restriction.Row,sq,mul_assoc] using Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => Finset.sum_le_sum (s := Finset.univ) fun k _ => h j k)

theorem positions_le (i : ℕ) :
    A.requests C v w ≤ positionCost d a i R M.dimension :=
  (A.requests_le C v w).trans (Nat.mul_le_mul_left _
    (C.index.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))

variable (E : Short.Engine) (hs : M.action.Simple)

def finish : LinearAnswer M v w :=
  let t := A.transport C v w E
  let z := C.adjust v w E hs t.1 (A.transport_exact C v w E)
  ⟨z.answer,z.exact,A.requests C v w + t.2 + z.charge⟩

theorem charged {W : ℕ} (i : ℕ) (hw : Short.Rate E (domainCost d a M.dimension) W) :
    (A.finish C v w E hs).charge ≤ positionCost d a i R M.dimension + W +
      scalarCost d M.dimension (Fintype.card P) W := by
  have ht : (A.transport C v w E).2 ≤ W := by
    rw [transport]
    cases A.allowed C v w with
    | none => exact Nat.zero_le _
    | some _ => exact hw (C.width_bound.trans (le_max_left _ _)) _ _
  exact Nat.add_le_add (Nat.add_le_add (A.positions_le C v w i) ht)
    (C.adjust_bound v w E hs hw _ (A.transport_exact C v w E))

def exponent (a i c : ℕ) :=
  max (max (positionPower a i) (windowPower a i c)+1) (scalarPower a i c)+1

theorem priced {c : ℕ} (hc : E.algorithm.Priced c) (h : M.Envelope i N)
    (D : M.Chain a (d+2+Nat.clog 2 N)) :
    (A.finish D v w E hs).charge ≤ projectedCap d N ^ exponent a i c := by
  have hz := base_two (d := d) h.large
  exact (A.charged D v w E hs i (rate h E hc)).trans (Size.plus hz
    (Size.plus hz (position (a := a) h) (le_refl (projectedCap d N ^ windowPower a i c)))
    (scalar h))

end GI.Vector.Affine.Frame.Images
