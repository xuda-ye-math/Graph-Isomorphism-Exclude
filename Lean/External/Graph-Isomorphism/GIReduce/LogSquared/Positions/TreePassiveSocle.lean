module

public import GIReduce.LogSquared.Positions.TreePassiveRestrict

@[expose] public section

/-!
# Pull the full product of minimal normal subgroups back to the residual group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {Q : Type} [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]

def layer := (Upper.system P).product.range.comap q

def axes : layer q P →* ∀ i, simpleType P i :=
  (MonoidHom.ofInjective (Upper.faithful P)).symm.toMonoidHom.comp
    (q.subgroupComap (Upper.system P).product.range)

include hq in
theorem axes_onto : Surjective (axes q P) :=
  (MonoidHom.ofInjective (Upper.faithful P)).symm.surjective.comp
    (q.subgroupComap_surjective _ hq)

theorem axes_agree (g : layer q P) : (Upper.system P).product (axes q P g) = q g.val :=
  congrArg Subtype.val ((MonoidHom.ofInjective (Upper.faithful P)).apply_symm_apply
    (q.subgroupComap _ g))

theorem axes_ker : (axes q P).ker = q.ker.subgroupOf (layer q P) := by
  ext g
  change axes q P g = 1 ↔ q g.val = 1
  rw [← axes_agree]
  exact ⟨fun he => by rw [he,map_one],fun he =>
    Upper.faithful P (he.trans (map_one _).symm)⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

