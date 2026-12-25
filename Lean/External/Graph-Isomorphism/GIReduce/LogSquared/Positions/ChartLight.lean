module

public import GIReduce.LogSquared.Positions.ChartMatrix

@[expose] public section

/-!
# Restriction of the lifted wreath action to the actual light coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

abbrev Light (A : Layout G X ι) (w : ι → ℕ) (u : ℕ) :=
  {x : X // w (A.color x) < Nat.clog 2 (u+2)}

abbrev Heavy (A : Layout G X ι) (w : ι → ℕ) (u : ℕ) :=
  {x : X // Nat.clog 2 (u+2) ≤ w (A.color x)}

theorem color (g : S) (x : X) : A.color ((η g).val.outer x) = A.color x :=
  D.lifted.color_eq (η g) x

def positions (g : S) : Equiv.Perm (Light A w u) :=
  (η g).val.outer.subtypePerm (fun x => by
    rw [color D η])

def light : S →* Wreath D.Base (Light A w u) where
  toFun g := ⟨fun x => (η g).val.base x.val,positions D η g⟩
  map_one' := by
    rw [map_one]
    refine Wreath.ext rfl (Equiv.ext fun x => Subtype.ext ?_)
    change (η 1).val.outer x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    rw [map_mul]
    refine Wreath.ext rfl (Equiv.ext fun x => Subtype.ext ?_)
    change (η (g*h)).val.outer x.val = (η g).val.outer ((η h).val.outer x.val)
    rw [map_mul]
    rfl

theorem local_range (x : Light A w u) :
    (localMap (light D η) x).range ≤ D.lifted.locals (A.color x.val) := by
  rintro _ ⟨g,rfl⟩
  exact D.lifted.local_mem (η g.val) x.val

theorem local_size (x : Light A w u) :
    Nat.card (localMap (light D η) x).range ≤ 2^(level u ^ 2) := by
  let _ := D.finite (A.color x.val)
  have : Finite (D.lifted.locals (A.color x.val)) :=
    Finite.of_equiv _ (D.encode _).toEquiv
  refine (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (local_range D η x))).trans
    ((D.size _).trans ?_)
  exact (inputs (Nat.zero_le u) x.property.le).2.2

end Chart

end Mixed
end GI.LogSquared.Positions
end

