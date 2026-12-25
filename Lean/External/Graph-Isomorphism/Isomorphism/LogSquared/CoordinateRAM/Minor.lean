module

public import Isomorphism.LogSquared.CoordinateRAM.DoubleIndex
public import GIReduce.LogSquared.Coordinates.StationaryMinor

@[expose] public section

/-! # Only the indexed fourth-power minors need scalar evaluation -/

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

abbrev formCount (z : ChiefJob) (a : z.D.activeSlots) (f : refineSlot z.D a = true) :=
  (selectedLines z.D a z.covers z.main f).val.length

def MinorTest : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    ∀ f : ∀ b, refineSlot (y b).D (a b) = true,
    ∀ g : ∀ b, (y b).D.slotFix (a b), Scan.Table Γ (fun b => (y b).act (g b).val) →
    ∀ i j : ∀ b, Fin (formCount (y b) (a b) (f b)),
    Num Γ (fun b => (i b).val) → Num Γ (fun b => (j b).val) →
    ∀ x t : ∀ b, Fin (((y b).D.activeDegree (a b))^4),
    Num Γ (fun b => (x b).val) → Num Γ (fun b => (t b).val) →
    Num Γ (fun b => bit (Physical.minorAt (y b).D (y b).covers (y b).main
      (a b) (f b) (g b) (i b) (j b) (x b) (t b)))

theorem stationary (counts : LineCounts) (test : MinorTest) : StationaryTest := by
  intro α Γ y h a ha f g hg m n hm hn
  let q := fun b => Physical.minorAt (y b).D (y b).covers (y b).main (a b) (f b) (g b)
  have hk := counts y h a ha f
  have ht := Cap.fixed_power ((layers h).activeDegree a ha) 4
  refine (findPair (q := fun b i j => ∀ x t, q b i j x t) hk hm hn ?_).congr
    (fun b => congrArg bit (propext (Physical.action_iff _ _ _ _ _ _ _ _).symm))
  intro β Δ e u i j hi hj
  apply everyPair (q := fun b => q (e b) (i b) (j b)) (ht.weaken u)
  intro γ Ω l v x t hx ht'
  let w := chain u v
  exact test _ (h.pull _ w) (fun z => a (e (l z))) (ha.weaken w)
    (fun z => f (e (l z))) (fun z => g (e (l z))) (Word.weaken hg w)
    (fun z => i (l z)) (fun z => j (l z)) (hi.weaken v) (hj.weaken v) x t hx ht'

theorem recover_minors (counts : LineCounts) (test : MinorTest) (fixed : FixedVisible) :
    Renders := recover_stationary counts (stationary counts test) fixed

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
