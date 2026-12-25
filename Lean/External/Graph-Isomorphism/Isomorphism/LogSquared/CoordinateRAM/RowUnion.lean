module

public import Isomorphism.LogSquared.CoordinateRAM.RowThreshold

@[expose] public section

/-! # Count each retained letter once, even in overlapping subsets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.Vector.Source
private theorem count_union {n : ℕ} (B : Fin 4 → Finset (Fin n)) :
    (∑ x, bit (∃ j, x ∈ B j)) = (Atoms.letters B).card := by
  classical
  have e : Finset.univ.filter (fun x => ∃ j, x ∈ B j) = Atoms.letters B := by
    ext x
    simp [Atoms.letters]
  rw [← e,Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∃ j, x ∈ B j <;> simp [bit,hx]

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Source
variable (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (hl : ∀ i, compress (y i).D (a i))

include h hr ha

theorem inUnion (v : ∀ i, Fin (Physical.count (y i).D (a i) (hl i)))
    (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (∃ j, v i ∈ Physical.retained (y i).D (y i).covers (y i).main
      (r i) (a i) (hl i) j)) := by
  refine someDigit (Num.const Γ 4) ?_
  intro β Δ e inc k hk
  have z := h.pull e inc
  exact retainedAt z (chartWidths z) (fun b => r (e b)) (hr.weaken inc)
    (fun b => a (e b)) (ha.weaken inc) (fun b => hl (e b)) k hk (fun b => v (e b))
    (hv.weaken inc)

theorem unionSize :
    Num Γ (fun i => (Atoms.letters (Physical.retained (y i).D (y i).covers (y i).main
      (r i) (a i) (hl i))).card) := by
  let n := fun i => Physical.count (y i).D (a i) (hl i)
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let B := fun i => Physical.retained (y i).D (y i).covers (y i).main (r i) (a i) (hl i)
  have u := inUnion (h.pull _ inc) (fun z => r z.1) (hr.liftFin n) (fun z => a z.1)
    (ha.liftFin n) (fun z => hl z.1) Sigma.snd (Num.finIndex Γ n)
  have hn := letterCount (layers h) a ha h.degree hl
  exact (hn.sumFin (f := fun i v => bit (∃ j, v ∈ B i j)) u).congr fun i => count_union (B i)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
