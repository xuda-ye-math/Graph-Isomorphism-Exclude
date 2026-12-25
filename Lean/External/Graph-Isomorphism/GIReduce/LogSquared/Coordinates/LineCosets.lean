module

public import GIReduce.LogSquared.Coordinates.Genuine
public import GIReduce.LogSquared.Coordinates.LineMultiplier

@[expose] public section

/-! # Reassembling line transport in the full label stabilizer

Each call works in a subgroup. The target is moved by the inverse coset
representative, so all lifts in the original stabilizer are retained.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Coordinates.LineCorrection
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Position.Batches

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (ρ : LinearRight F G V) (K : Subgroup G) (v w : V)

theorem lines_closed : TernaryClosed (lines ρ v w) := by
  rintro g h k ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  have back := congrArg (ρ.act h⁻¹) hb
  rw [map_smul,← ρ.act_mul,mul_inv_cancel,ρ.act_one] at back
  refine ⟨c * (b⁻¹ * a),?_⟩
  rw [Units.val_mul,Units.val_mul,mul_smul,mul_smul,ρ.act_mul,ρ.act_mul,
    ← map_smul,← map_smul,← map_smul (ρ.act h⁻¹),ha,← back,← mul_smul,← Units.val_mul,
    inv_mul_cancel,Units.val_one,one_smul]
  exact hc

theorem lines_shift (g : G) :
    lines (ρ.comap K.subtype) v (ρ.act g⁻¹ w) =
      {x : K | x.val * g ∈ lines ρ v w} := by
  ext x
  change (∃ c : Fˣ, (c : F) • ρ.act x.val v = ρ.act g⁻¹ w) ↔
    ∃ c : Fˣ, (c : F) • ρ.act (x.val * g) v = w
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,by rw [ρ.act_mul,← map_smul,hc,← ρ.act_mul,inv_mul_cancel,ρ.act_one]⟩
  rintro ⟨c,hc⟩
  exact ⟨c,by rw [← hc,map_smul,← ρ.act_mul,mul_inv_cancel_right]⟩

variable {b : ℕ} (rs : List G) (hr : Covers K rs)
    (solve : ∀ z, Dispatch.Result (lines (ρ.comap K.subtype) v z) 0 b)

def full : Dispatch.Result (lines ρ v w) 0 (rs.length * b) :=
  Dispatch.Result.gather K (fun g =>
    (solve (ρ.act g⁻¹ w)).replace (lines_shift ρ K v w g)) rs hr (lines_closed ρ v w)

theorem full_answer :
    (full ρ K v w rs hr solve).answer = GeneratorCoset.merge (rs.map fun g =>
      Dispatch.Result.shift K.subtype g (solve (ρ.act g⁻¹ w)).answer) := by
  unfold full Dispatch.Result.gather
  simp only [List.map_map]
  rfl

end GI.LogSquared.Coordinates.LineCorrection
end
