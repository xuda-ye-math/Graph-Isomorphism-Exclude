module

public import GIReduce.LogSquared.Positions.ChartBands

@[expose] public section

/-!
# Heavy position matrices on the subgroup fixing every heavy name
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

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

def arrow (x : Heavy A w u) : S →* D.Base where
  toFun g := (η g).val.base x.val
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by
    rw [map_mul]
    have he : (η g).val.outer⁻¹ x.val = x.val :=
      Equiv.Perm.inv_eq_iff_eq.mpr (fixedNames g x).symm
    change (η g).val.base x.val * (η h).val.base ((η g).val.outer⁻¹ x.val) = _
    rw [he]

def heavy : Named S (Heavy A w u) where
  E x := (D.chart (A.color x.val)).F
  V x := space D (A.color x.val)
  action x := Movement.pull (localAction D (A.color x.val)) (arrow D η fixedNames x)

instance heavy_finite (x : Heavy A w u) : Fintype ((heavy D η fixedNames).E x) :=
  (D.chart _).finiteF

theorem heavy_width (x : Heavy A w u) :
    (heavy D η fixedNames).width x = w (A.color x.val) := by
  refine Eq.trans ?_ (D.heavy_weight _)
  exact congrArg (fun z => z * Nat.clog 2 (Nat.card (D.chart (A.color x.val)).F))
    ((finrank_pi (R := (D.chart (A.color x.val)).F)
      (ι := (D.chart (A.color x.val)).I)).trans Nat.card_eq_fintype_card.symm)

theorem heavy_dim :
    (heavy D η fixedNames).dimensions ≤ LinearLayout.mass A w := by
  refine Finset.sum_le_sum_of_injOn (fun x : Heavy A w u => x.val)
    Subtype.val_injective.injOn (Finset.subset_univ _) ?_ (fun _ _ _ => Nat.zero_le _)
  exact fun x _ => dimension D (A.color x.val)

theorem heavy_idle (x : Heavy A w u) (g : S) :
    (∀ v, ((heavy D η fixedNames).action x).act g v = v) ↔ (η g).val.base x.val = 1 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨v,hv⟩ := read D _ (D.lifted.local_mem (η g) x.val) hn
    exact hv (h v)
  intro h v
  change (localAction D (A.color x.val)).act ((η g).val.base x.val) v = v
  rw [h]
  exact (localAction D (A.color x.val)).act_one v

end Chart

end Mixed
end GI.LogSquared.Positions
end

