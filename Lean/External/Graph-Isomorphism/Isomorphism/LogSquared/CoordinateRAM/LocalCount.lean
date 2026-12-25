module

public import Isomorphism.LogSquared.CoordinateRAM.Anchor

@[expose] public section

/-! # Extra radices only need local counts on nonalternating representatives -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine

def LocalCounts : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob),
    ChartData Γ y → ∀ a : ∀ b, (y b).D.activeSlots,
    Spectral.At Γ (fun b => (y b).D.activeRows) a → (∀ b, ¬compress (y b).D (a b)) →
    Num Γ (fun b => Physical.localCount (y b).D (y b).covers (y b).main (a b))

include h in
theorem extras (plain : LocalCounts) (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a) :
    Num Γ (fun b => extraWidth (y b) (a b)) := by
  let r := fun b => (orbits (y b).D).embed ((orbits (y b).D).kind (a b))
  have hr := (orbitData (layers h) a ha).1
  let L := fun b => compress (y b).D (r b)
  apply ChiefScan.Layers.Axes.branch (P := L) (compression (layers h) r hr)
  · apply (Num.const _ 1).congr
    intro z
    have hz : compress (y z.val).D (r z.val) := z.property
    unfold extraWidth
    rw [Physical.extraCount,Physical.localCount]
    split
    · rename_i e
      exact (((refine_iff _ _).mp e).1 hz).elim
    · rfl
  · let e := @Subtype.val α (fun b => ¬L b)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact (plain _ (h.pull _ inc) (fun z => r (e z)) (hr.weaken inc)
      (fun z => z.property)).congr fun z => (Physical.extraCount _ _ _ _).symm

theorem extraVisible (plain : LocalCounts) : ExtraVisible := by
  intro α Γ y h
  let n := fun b => (y b).D.activeRows.length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact extras (h.pull _ inc) plain (fun z => (y z.1).D.activeRows.get z.2)
    ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩

theorem recover_local (plain : LocalCounts) (test : MovingVisible) (f : FixedVisible) :
    Renders := recover_extra (extraVisible plain) test f

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
