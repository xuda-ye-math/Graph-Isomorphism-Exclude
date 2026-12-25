module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutRow

@[expose] public section

/-! # The cut scan uses only the existing subset allowance -/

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

section
variable (v : CutRow)

abbrev χ := watch v.a.D (namedMap v.a.D v.a.upper.subtype) v.k
abbrev H := v.χ.ker
abbrev testKernel (g : v.stab) := decide (v.χ g = 1)
theorem kernel_iff (g : v.stab) : v.testKernel g ↔ g ∈ v.H :=
  by rw [testKernel,decide_eq_true_eq]; rfl
abbrev bound := 48 ^ (region v.k.val).card
abbrev reps := tails v.H v.testKernel v.kernel_iff v.stable v.bound
abbrev kernel := smallGenerators v.H v.testKernel v.kernel_iff v.stable v.bound

theorem cutIndex : v.H.index ≤ v.bound :=
  cut_bound v.a.D (namedMap v.a.D v.a.upper.subtype) v.k

theorem allowed {m : ℕ} (hm : 2 ^ Fintype.card v.a.X ≤ m) : v.H.index ≤ m ^ 6 := by
  apply v.cutIndex.trans
  calc
    _ ≤ 48 ^ Fintype.card v.a.X := Nat.pow_le_pow_right (by decide) (Finset.card_le_univ _)
    _ ≤ (2 ^ 6) ^ Fintype.card v.a.X := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ Fintype.card v.a.X) ^ 6 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hm _

theorem sameCut {m : ℕ} (hm : v.H.index ≤ m) :
    tails v.H v.testKernel v.kernel_iff v.stable m = v.reps ∧
    smallGenerators v.H v.testKernel v.kernel_iff v.stable m = v.kernel := by
  let _ := v.a.upper_finite
  exact sameScan v.H v.testKernel v.kernel_iff v.stable
    (stabRows_generated v.s v.act v.k v.generated) hm v.cutIndex
end

structure ScanCut (Γ : Formula.Context α) (b : α → CutRow) : Prop extends Display Γ b where
  cap : ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (b i).a.X ≤ m i
  belongs : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (b (e i)).stab, Scan.Table Δ (fun i => (b (e i)).u (g i)) →
      Num Δ (fun i => bit (g i ∈ (b (e i)).H))

namespace ScanCut
variable (h : ScanCut Γ b)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α}
    (j : Inclusion Γ Δ e) : ScanCut Δ (b ∘ e) where
  toDisplay := h.toDisplay.pull j
  cap := by
    obtain ⟨m,hm,le⟩ := h.cap
    exact ⟨_,hm.weaken j,fun i => le (e i)⟩
  belongs {_} {_} {f} k := h.belongs (e := e ∘ f)
    ⟨k.port ∘ j.port, fun l i => (k.value (j.port l) i).trans (j.value l (f i))⟩

theorem equal : Seed.Matches Γ (fun i => cosets (b i).H)
    (fun _ => QuotientGroup.mk 1) (fun i => (b i).u) := by
  intro β Δ e r he g z hg hz
  have j : Inclusion Γ Δ e := ⟨r,he⟩
  have hn := h.names.total.weaken j
  have wt : Scan.Table Δ (fun i => (b (e i)).u (g i * (z i)⁻¹)) :=
    Word.congr (hg.mul (hz.inv hn) hn) fun i => by
      let f := (b (e i)).u
      exact congrArg (Codec.permutation _).put ((map_mul f (g i) (z i)⁻¹).trans
        (congrArg (fun a => f (g i) * a) (map_inv f (z i)))).symm
  exact (h.belongs j (fun i => g i * (z i)⁻¹) wt).congr
    fun i => congrArg bit (propext (cosets_iff (b (e i)).H (g i) (z i)).symm)
end ScanCut

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
