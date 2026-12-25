module

public import GIReduce.LogSquared.Positions.TreeDualImageLine

@[expose] public section

/-!
# Identify the full projective fibre and show that the kernel acts by field units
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
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.Vector.Affine
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] (N : GI.Vector.Affine.Frame.{0,0} p P d)
    (hs : N.action.Simple) (v w : N.V) (hv : v ≠ 0) (hw : w ≠ 0)
local notation "𝔼" => GI.FiniteAlgebra.LinearRight.commutant (GI.Vector.Affine.Frame.action N) (GI.Vector.Affine.Frame.opBasis N)
local notation "field₀" => IsField.toField (GI.Vector.Affine.Frame.endomorphism_field N hs (nontrivial_of_ne v 0 hv))

include hs hv hw in
theorem axis_set :
    let _ : Field 𝔼 := field₀
    Cut.axes (lineAction N hs v hv) v w = N.projectiveSet v w := by
  let _ : Field 𝔼 := field₀
  ext g
  have hg : N.action.act g v ≠ 0 :=
    fun eq => hv ((N.action.bijective g).1 (eq.trans (map_zero _).symm))
  rw [N.projective_mem]
  change (lineAction N hs v hv).subspaces.act (rowSpan 𝔼 [v]) g = rowSpan 𝔼 [w] ↔ _
  rw [Cut.move_axis,le_antisymm_iff,le_antisymm_iff (a := N.action.annihilator _)]
  exact ((and_congr (axis_order N hs v hv w (N.action.act g v) hw)
    (axis_order N hs v hv (N.action.act g v) w hg))).trans and_comm

variable {H B : Type} [Group H] [Group B] (f : N.G →* H) (δ : N.G →* B) {M : ℕ}
    (lay : ImageLayer f δ p M)

include lay hs hv in
theorem axis_scalar (k : N.G) (hk : k ∈ f.ker) :
    let _ : Field 𝔼 := field₀
    ∃ c : (𝔼)ˣ, ∀ z, (lineAction N hs v hv).act k z = (c : 𝔼) • z := by
  let _ : Field 𝔼 := field₀
  let _ : FiniteDimensional (ZMod p) N.V := Module.Finite.of_finite
  let u : 𝔼 := ⟨N.action.act k,genuine_central f δ lay N.action hs N.opBasis k hk⟩
  have hn : u ≠ 0 := by
    intro h
    have e : N.action.act k v = 0 := LinearMap.congr_fun (congrArg Subtype.val h) v
    exact hv ((N.action.bijective k).1 (e.trans (map_zero _).symm))
  exact ⟨Units.mk0 u hn,fun _ => rfl⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

