module

public import GIReduce.LogSquared.Positions.TreeDualSocleAction

@[expose] public section

/-!
# The terminal derived group maps centrally onto all large components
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
open Function
variable {G I : Type} [Group G] [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Group.IsPerfect (T i)] (B : Subgroup G) (π : B →* ∀ i, T i)
    (hp : Surjective π) (m : ℕ)

def lastRead := π.comp (Subgroup.inclusion (Terminal.last_le B m))

include hp in
theorem last_surjective : Surjective (lastRead B π m) := by
  have hl : ∀ i, terminalAxis π m i ≤ Subgroup.derivedSeries B m :=
    fun i => Subgroup.map_derivedSeries_le_derivedSeries (pureGroup π i).subtype m
  intro y
  obtain ⟨x,hx⟩ := axes_cover π hp m _ hl y
  exact ⟨⟨x.val.val,x.val,x.property,rfl⟩,hx⟩

include hp in
theorem last_central [Group.IsSolvable π.ker] [Finite G] (hb : Nat.card B ≤ 2^m)
    (h : jointDefect π m = ⊥) :
    (lastRead B π m).ker ≤ center (Terminal.last B m) := by
  let u := Subgroup.inclusion (Terminal.last_le B m)
  intro x hx
  apply mem_center_iff.mpr
  intro y
  have hy : u y ∈ Subgroup.derivedSeries B m := by
    obtain ⟨v,hv,he⟩ := y.property
    exact (show v = u y from Subtype.ext he) ▸ hv
  have hc := derived_commutes π hp m hb h
  apply (Subgroup.inclusion_injective (Terminal.last_le B m))
  rw [map_mul,map_mul]
  exact (mem_centralizer_iff.mp (hc hy) (u x) hx).symm

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

