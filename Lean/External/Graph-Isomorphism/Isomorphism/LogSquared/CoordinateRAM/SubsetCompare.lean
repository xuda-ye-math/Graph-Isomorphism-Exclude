module

public import Isomorphism.LogSquared.CoordinateRAM.SubsetIndex
public import Isomorphism.LogSquared.CoordinateRAM.Across
public import GIReduce.LogSquared.Coordinates.SubsetMove
public import Isomorphism.LogSquared.FactorRAM.Criterion

@[expose] public section

/-! # Compare one pair of retained subsets using the transported letter -/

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
variable (w : Widths Γ y) (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (hl : ∀ i, compress (y i).D (a i))

variable (s : ∀ i, Index (y i)) (hs : Num Γ (fun i => (s i).val))
    (g : ∀ i, (y i).N.G) (hg : Scan.Table Γ (fun i => (y i).act (g i)))

open GI.RAM.First.Quartic.LabelScheme
include h w hr hs ha hg

theorem sameSet (k : α → Fin 4) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit (Physical.agreesOn (y i).D (y i).covers (y i).main (r i) (s i)
      (g i) (a i) (hl i) (k i))) := by
  let b := fun i => (y i).D.activePerm (g i) (a i)
  let hl' := fun i => (stable (y i).D (a i) (g i)).mpr (hl i)
  have hb := (layers h).activePerm a ha g hg
  let n := fun i => Physical.count (y i).D (b i) (hl' i)
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hv := Num.finIndex Γ n
  have ht := transportLetter ((layers h).liftFin n) (fun z => a z.1) (ha.liftFin n)
    (h.degree.liftFin n) (fun z => hl z.1) (fun z => g z.1) (Word.liftFin hg n)
    (fun z => b z.1) (hb.liftFin n) (fun _ => rfl) (fun z => hl' z.1) Sigma.snd hv
  have l := retainedAt (h.pull _ inc) (w.pull _ inc) (fun z => r z.1) (hr.liftFin n)
    (fun z => b z.1) (hb.liftFin n) (fun z => hl' z.1) (fun z => k z.1) (hk.liftFin n) Sigma.snd hv
  have u := retainedAt (h.pull _ inc) (w.pull _ inc) (fun z => s z.1) (hs.liftFin n)
    (fun z => a z.1) (ha.liftFin n) (fun z => hl z.1) (fun z => k z.1) (hk.liftFin n) _ ht
  let q := fun i (v : Fin (n i)) =>
    v ∈ Physical.retained (y i).D (y i).covers (y i).main (r i) (b i) (hl' i) (k i) ↔
      letterMove (y i).D (g i) (a i) (b i) rfl (hl i) (hl' i) v ∈
        Physical.retained (y i).D (y i).covers (y i).main (s i) (a i) (hl i) (k i)
  exact bit_forall (q := q) (letterCount (layers h) b hb h.degree hl') (FactorPlay.Turning.iff_bit l u)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
