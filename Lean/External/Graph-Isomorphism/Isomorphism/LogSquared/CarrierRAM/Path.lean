module

public import GIReduce.Bound.LogSquared.VectorEntry.Attachment
public import GIReduce.Vector.Homogeneous.Quartic.Split.Enlarged

@[expose] public section

/-! # Monotonicity of mixed path parameters for the attachment representation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open Mixed
variable {a b : ℕ} {x y : State}

theorem enlarge_edge (edge : Edge d a x y) (hab : a ≤ b) : Edge d b x y := by
  have h : x.weight a ≤ x.weight b := Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _
  have h₂ := Nat.mul_le_mul_left 2 h
  refine ⟨edge.step,edge.localOrder,edge.order.imp_right ?_,edge.change.imp_right ?_⟩
  · rintro ⟨hx,hy,v,hv,ho⟩
    exact ⟨hx,hy,v,hv.trans (Nat.add_le_add_left (Nat.pow_le_pow_left h _) _),ho⟩
  · rintro ⟨drop,g⟩
    exact ⟨drop,g.mass,g.domain.trans h₂,g.parts.imp_right (fun p => p.trans h₂),
      g.cover.imp_right (Or.imp_right (fun p => p.trans h₂))⟩

theorem enlarge_path (path : Path d a x y) (hab : a ≤ b) : Path d b x y := by
  induction path with
  | start => exact .start
  | extend _ edge ih => exact .extend ih (enlarge_edge edge hab)

theorem carried (path : Track.Reaches R e y) : Reached R e y :=
  enlarge_path path (Nat.pow_le_pow_left (Scales.mk d).degree_le_P e)

end GI.LogSquared.Wide.VectorEntry.Carrier
end
