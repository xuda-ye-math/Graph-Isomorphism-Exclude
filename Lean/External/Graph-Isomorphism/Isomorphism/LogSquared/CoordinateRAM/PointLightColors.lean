module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightRepresentatives

@[expose] public section

/-! # Read color equality on all fibers of a layout -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

namespace CutRow
variable {b : α → CutRow}


open GI.Position.Equalizer GI.Position.WreathAction

def SameColors (Γ : Formula.Context α) (x : α → PointBoard) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j k : ∀ i, (x (e i)).Place, Num Δ (fun i => (j i).val) →
      Num Δ (fun i => (k i).val) → Num Δ (fun i => bit
        ((x (e i)).A.color (Ordered.slot (x (e i)).places (j i)) =
          (x (e i)).A.color (Ordered.slot (x (e i)).places (k i))))

theorem SameColors.pull (s : SameColors Γ x)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    SameColors Δ (fun i => x (e i)) :=
  fun {_} {_} {f} j => s (e := e ∘ f)
    ⟨j.port ∘ inc.port,fun k i => (j.value (inc.port k) i).trans (inc.value k (f i))⟩

theorem compare_all (c : Colors Γ x)
    (blocks : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j k : ∀ i, (x (e i)).Place, Num Δ (fun i => (j i).val) →
        Num Δ (fun i => (k i).val) →
        (∀ i, ¬(x (e i)).A.letter ((x (e i)).A.color (Ordered.slot (x (e i)).places (j i)))) →
        (∀ i, ¬(x (e i)).A.letter ((x (e i)).A.color (Ordered.slot (x (e i)).places (k i)))) →
        Num Δ (fun i => bit ((x (e i)).A.color (Ordered.slot (x (e i)).places (j i)) =
          (x (e i)).A.color (Ordered.slot (x (e i)).places (k i))))) :
    SameColors Γ x := by
  intro β Δ e inc j k hj hk
  let col := fun (v : ∀ i, (x (e i)).Place) i =>
    (x (e i)).A.color (Ordered.slot (x (e i)).places (v i))
  let L := fun v i => (x (e i)).A.letter (col v i) = true
  apply cases_word (P := L k) (c.marked inc k hk)
  · let f := @Subtype.val β (L k)
    have z : Inclusion Δ (Δ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    exact (c.pull inc).same z (fun i => j (f i)) (fun i => k (f i)) (hj.weaken z) (hk.weaken z) (fun i => i.property)
  let f := @Subtype.val β (fun i => ¬L k i)
  have z : Inclusion Δ (Δ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  apply cases_word (P := fun i => L j (f i)) ((c.marked inc j hj).weaken z)
  · apply (Num.const _ 0).congr
    intro i
    have ne : col j (f i.val) ≠ col k (f i.val) :=
      fun h => i.val.property ((congrArg (x (e (f i.val))).A.letter h).symm.trans i.property)
    exact (show bit (col j (f i.val) = col k (f i.val)) = 0 by simp [bit,ne]).symm
  let g := @Subtype.val (Subtype (fun i => ¬L k i)) (fun i => ¬L j (f i))
  have t : Inclusion Γ ((Δ.reindex f).reindex g) (e ∘ f ∘ g) :=
    ⟨inc.port,fun p i => inc.value p (f (g i))⟩
  exact blocks t (fun i => j (f (g i))) (fun i => k (f (g i)))
    (hj.weaken (show Inclusion Δ ((Δ.reindex f).reindex g) (f ∘ g) from ⟨id,fun _ _ => rfl⟩))
    (hk.weaken (show Inclusion Δ ((Δ.reindex f).reindex g) (f ∘ g) from ⟨id,fun _ _ => rfl⟩))
    (fun i => i.property) (fun i => i.val.property)

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
