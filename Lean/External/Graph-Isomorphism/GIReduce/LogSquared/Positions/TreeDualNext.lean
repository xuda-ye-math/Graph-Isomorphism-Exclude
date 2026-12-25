module

public import GIReduce.LogSquared.Positions.TreeDualChange
public import GIReduce.LogSquared.Positions.TreePassiveRoundAlpha

@[expose] public section

/-!
# Inflate the image to the retained groups and keep the actual passive image
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Function Module
variable {I H P : Type} [Group H] [Group P] {T : I → Type} [∀ i, Group (T i)]
    {p r : ℕ} (d : ∀ i, Piece (T i) p r)

abbrev nextGroup (P : Type) [Group P] := P × (∀ i, (d i).tag.pair.position)

def inflate (P : Type) [Group P] : nextGroup d P →* P × (∀ i, T i) :=
  (MonoidHom.fst _ _).prod ((Paired.joint (fun i => (d i).tag.pair)).comp (MonoidHom.snd _ _))

theorem inflate_onto : Surjective (inflate d P) := by
  rintro ⟨a,t⟩
  choose v hv using fun i => (d i).tag.pair.simple_onto (t i)
  exact ⟨(a,v),Prod.ext rfl (funext hv)⟩

variable (v : ∀ i, H →* (d i).tag.pair.position)

def naturalNamed : Named H I where
  E := fun i => (d i).tag.pair.model.field
  V := fun i => (d i).tag.pair.space
  action := fun i => Movement.right (((d i).tag.pair.linear.comp (d i).tag.pair.second).comp (v i))

theorem natural_labels (q : H →* P) (hj : ∀ x, q x = 1 → (∀ i, v i x = 1) → x = 1) :
    Labels (naturalNamed d v) q v := by
  refine ⟨hj,?_⟩
  intro i x hx
  apply (d i).tag.pair.center_action
  intro y
  change (d i).tag.pair.linear ((d i).tag.pair.second ((v i x)⁻¹)) y = y
  rw [← map_inv]
  exact hx y

theorem named_charge [Fintype I] :
    (naturalNamed d v).squareCost = ∑ i, (d i).weight := by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ Nat.mul (d i).tag.pair.dim (d i).tag.pair.width

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

