module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Recover

@[expose] public section

/-!
# Combining a small-index family of line tests

One membership test suffices to compute the right transversal.
Every branch has a shifted target and the same source subgroup.
Their lifted union is a transporter, so the standard coset merge
is exact even if several branches are nonempty.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Position.Batches

variable {p d c b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (A : C.Action i F V) (v w : V)

theorem closed : TernaryClosed (A.lines v w) := by
  rintro g h k ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  have he := congrArg (A.ρ.act h⁻¹) (ha.trans hb.symm)
  rw [map_smul,map_smul,← A.ρ.act_mul,← A.ρ.act_mul,mul_inv_cancel,A.ρ.act_one] at he
  refine ⟨c * (b⁻¹ * a),?_⟩
  rw [A.ρ.act_mul,Units.val_mul,Units.val_mul,mul_smul,mul_smul,← map_smul,← map_smul,
    he,← mul_smul,Units.inv_mul,one_smul,hc]

variable (K : Subgroup (C.labels.stabilizer i))

def test (g : C.labels.stabilizer i) : Set K :=
  {u | ∃ a : Fˣ, (a : F) • A.ρ.act u.val v = A.ρ.act g⁻¹ w}

theorem test_eq (g : C.labels.stabilizer i) :
    A.test v w K g = {u : K | u.val * g ∈ A.lines v w} := by
  ext u
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [A.ρ.act_mul,← map_smul,ha,← A.ρ.act_mul,inv_mul_cancel,A.ρ.act_one]
  rintro ⟨a,ha⟩
  refine ⟨a,?_⟩
  have he := congrArg (A.ρ.act g⁻¹) ha
  rw [map_smul,← A.ρ.act_mul,mul_inv_cancel_right] at he
  exact he

def split [DecidableEq P] (hg : GammaHat d N.G)
    (member : C.labels.stabilizer i → Bool) (hm : ∀ g, member g = true ↔ g ∈ K)
    (hi : K.index ≤ c) (solve : ∀ g, Dispatch.Result (A.test v w K g) 0 b) :
    Dispatch.Result (A.lines v w) 0 (c*b) :=
  let R := C.numbered i hg
  let ws := tails K member hm R.gens c
  let hw := tails_spec K member hm R.gens c R.generated hi
  (Dispatch.Result.gather K (fun g => (solve g).replace (A.test_eq v w K g))
    ws hw.2 (A.closed v w)).relax (Nat.mul_le_mul_right _ hw.1)

end GI.Vector.Affine.Frame.Coordinate.Chart.Action
