module

public import GIMachine.Auxiliary.SingleExponential.Operators.Result
public import GIReduce.Auxiliary.SingleExponential.Forest.Output
public import GIReduce.Auxiliary.SingleExponential.Projection.Union
public import GIReduce.Auxiliary.SingleExponential.Operators.Narrow

@[expose] public section

/-!
# The fixed-center algorithm on a normalized frame

Scan the two ordered families of masks. A detected restriction either
supplies a proper leaf algebra or produces a smaller two-unit request.
If all probes are free, use just the transfer at the identity.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K C V : Type} [Field K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]

open Recursion

variable {q : Instance} {f : Frame Forest.history q} {r : ℕ}
    (D : Forest.Display f (Fin r))

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
variable {n m : ℕ} (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) C)
variable [Finite V] [Finite C] (x y : V)

def retained (d : Finset (Fin r)) (hd : D.parts.Balanced d)
    {B : Coefficients K f.K C} (P : Anchor B V)
    (h : D.parts.block dᶜ ≤ B.σ.ker) (j : D.parts.block d ≤ B.σ.ker) (pos : 0 < n)
    {S T : Set f.K} (strict : T ≠ Set.univ) (keeps : S ⊆ T)
    (e : T = D.parts.mask d ⁻¹' (P.request (ZMod p) h j (cross_compl D.parts d)).solutions x y) :
    Smaller S q.degree n p where
  job := child P b c pos h (D.gens dᶜ) (D.gens_top dᶜ) j (cross_compl D.parts d)
    (D.action d) (D.faithful d) (D.gens d) (D.gens_top d) x y
  size := by rw [degree,D.domain_size]; exact hd.2
  rank := by rw [dimension]
  env := by rw [environment]
  strict := child_proper D.parts d e strict
  convert := restore D.parts d f.localList f.local_top e strict keeps

variable (small : ∀ i, 12 * D.parts.n i ≤ q.degree)
    (P : Anchor (Coefficients.constant (K := K) (G := f.K) (C := C)) V)
    (hx : P.read x = 1) (hy : P.read y = 1)

def cut (rev : Bool) (i : Fin r)
    (strict : (Narrow.test D.parts small P rev i).solutions x y ≠ Set.univ) :
    Smaller (P.exactTest.solutions x y) q.degree n p := by
  let Q := Narrow.test D.parts small P rev i
  let pos := positive b Q strict
  have hd := Narrow.balanced D.parts small rev i
  have keeps := Q.necessary x y
  cases rev
  · exact retained D b c x y _ hd P (linear _) (linear _) pos strict keeps
      (forward D.parts _ P (ZMod p) hx y)
  let _ : Finite Cᵐᵒᵖ := Finite.of_injective unop unop_injective
  exact retained D b (c.map (opLinearEquiv (ZMod p))) x y _ hd P.flip
    (linear _) (linear _) pos strict keeps (backward D.parts _ P (ZMod p) hx y)

open Classical in
def selected (rev : Bool) (i : Fin r)
    (hi : Narrow.seek D.parts small P x y rev = some i) : Result P x y q.degree n p :=
  let Q := Narrow.test D.parts small P rev i
  let d := Narrow.mask D.parts small rev i
  if all : Q.solutions x y = Set.univ then
    let u (z : V) (g : f.K) := P.projectedReply b c (linear _) (D.gens dᶜ) (D.gens_top dᶜ)
      x z hx g rev
    .proper Q (supply Q all (fun t => Narrow.found D.parts small P x y hi ⟨all,t⟩) (u x) (u y 1))
  else .cut (cut D b c x y small P hx rev i all)

def narrow : Result P x y q.degree n p :=
  match e : Narrow.seek D.parts small P x y false with
  | some i => selected D b c x y small P hx false i e
  | none =>
    match t : Narrow.seek D.parts small P x y true with
    | some i => selected D b c x y small P hx true i t
    | none =>
      let _ : Finite q.G := q.D.finite
      stationary P b c x y hx hy q.degree (Narrow.fixed D.parts small P x y e t)

def fixedCenter : Forest.Displayed f → Result P x y q.degree n p
  | .trivial h => stationary P b c x y hx hy q.degree
      (fun g => (h.elim g 1).symm ▸ P.ρ.act_one x)
  | .product _ _ a ha _ _ _ => narrow a b c x y ha P hx hy

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
