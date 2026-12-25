module

public import Isomorphism.LogSquared.CoordinateRAM.RowAllowance

@[expose] public section

/-! # Right coset comparisons in the numbered chief group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

section
variable (y : ChiefJob) (i : Index y)

abbrev stabilizerAt := (Native.original y.D y.covers y.main (atRow y i)).group

local instance rowWhole : Fintype (Native.Whole y.D y.covers y.main (orbits y.D)) :=
  Fintype.ofFinite _

abbrev rowTest :=
  (Native.original y.D y.covers y.main (atRow y i)).test y.covers y.main (orbits y.D)

-- Keep the limit expression intact during elaboration of the membership proof.
local notation "limitAt" =>
  Native.Row.limit (Native.original y.D y.covers y.main (atRow y i)) y.covers y.main (orbits y.D)

theorem rowTest_iff : ∀ g, rowTest y i g = true ↔ g ∈ limitAt :=
  (Native.original y.D y.covers y.main (atRow y i)).test_iff y.covers y.main (orbits y.D)

abbrev rowReps :=
  representativesAt y.D y.covers y.main (atRow y i) y.size

abbrev rowGens :=
  generatorsAt y.D y.covers y.main (atRow y i) y.size

theorem exactScan :
    GI.Position.Batches.tails limitAt (rowTest y i) (rowTest_iff y i)
      (initialRows y i) (upper y) = rowReps y i ∧
    smallGenerators limitAt (rowTest y i) (rowTest_iff y i)
      (initialRows y i) (upper y) = rowGens y i :=
  sameScan limitAt (rowTest y i) (rowTest_iff y i) (initialRows y i)
    (first_top y.D y.covers y.main (atRow y i))
    ((scanBound y i).trans (allowance_le y)) (scanBound y i)

end

def ReadsCut : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ g : ∀ b, stabilizerAt (y b) (i b),
      Scan.Table Γ (fun b => rowAct (y b) (i b) (g b)) →
      Num Γ (fun b => bit (g b ∈ subgroupAt (y b) (i b)))

variable {y : α → ChiefJob}
    (h : ChartData Γ y) (l : Columns Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))

include h l hi

theorem rowMatches (test : ReadsCut) :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun b => cosets (subgroupAt (y b) (i b)))
      (fun _ => QuotientGroup.mk 1) (fun b => rowAct (y b) (i b)) := by
  intro β Δ e r he g z hg hz
  have p := h.pull e ⟨r,he⟩
  have hn := p.data.degree
  have wt : Scan.Table Δ (fun b => rowAct (y (e b)) (i (e b)) (g b * (z b)⁻¹)) :=
    Word.congr (hg.mul (hz.inv hn) hn) fun b => by
      let u := rowAct (y (e b)) (i (e b))
      exact congrArg (Codec.permutation _).put ((map_mul u (g b) (z b)⁻¹).trans
        (congrArg (fun a => u (g b) * a) (map_inv u (z b)))).symm
  exact (test _ p (l.pull e ⟨r,he⟩) (fun b => i (e b)) (hi.pull e r he)
    (fun b => g b * (z b)⁻¹) wt).congr fun b => congrArg bit (propext
      (cosets_iff (subgroupAt (y (e b)) (i (e b))) (g b) (z b)).symm)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
