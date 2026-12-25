module

public import GIReduce.LogSquared.Positions.TreeDualDetectSpan

@[expose] public section

/-! # A site whose retraction agrees on the entire moving space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

open GI.Vector.Source GI.Linear GI.Abelian.Heavy.Normalizer
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (σ : G →* (V ≃ₗ[F] V)) {p r : ℕ} (k : High G p r)
    [Finite V] [IsSemisimpleModule (Family.algebra σ) V] (hi : Injective σ)

include hi in
theorem loudFaithful : Injective ((loud σ k.E).domRestrict k.E) := by
  have := restrict_normal σ k.E
  rw [loud_restrict]
  exact active_faithful _ (hi.comp k.E.subtype_injective)

def reader : innerPreimage σ k.E →* k.E :=
  (read_exists k.E (loud σ k.E) (loudFaithful σ k hi)).choose

theorem agrees (x : innerPreimage σ k.E) :
    loud σ k.E (reader σ k hi x).val = loud σ k.E x.val :=
  (read_exists k.E (loud σ k.E) (loudFaithful σ k hi)).choose_spec x

theorem read_iff (x : innerPreimage σ k.E) (y : k.E) :
    reader σ k hi x = y ↔ loud σ k.E x.val = loud σ k.E y.val := by
  constructor
  · rintro rfl
    exact (agrees σ k hi x).symm
  exact fun h => loudFaithful σ k hi ((agrees σ k hi x).trans h)

def site : Site G (quiet σ k.E).range k.T (sectionBits r) where
  E := k.E
  K := innerPreimage σ k.E
  normalE := inferInstance
  normalK := inferInstance
  inside := le_inner σ k.E
  passive := (quiet σ k.E).rangeRestrict
  kills := by rw [MonoidHom.ker_rangeRestrict]; exact quiet_kernel σ k.E
  read := reader σ k hi
  exact_read x h :=
    together k.E σ hi ((MonoidHom.mem_ker.mp
      (quiet_kernel σ k.E (reader σ k hi x).property)).trans
        (congrArg Subtype.val h).symm) (agrees σ k hi x)
  p := k.projection
  onto := k.onto
  central := k.central
  quotient := k.small
  light := quiet_small σ k.E k.small
  large := k.large

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
