module

public import Isomorphism.LogSquared.CoordinateRAM.KeptSlots
public import GIReduce.LogSquared.Coordinates.RowGate

@[expose] public section

/-! # Combine the tests on the same element of the stabilizer -/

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

def atomicTest (y : ChiefJob) (i : Index y) (g : stabilizerAt y i) :=
  (Native.original y.D y.covers y.main (atRow y i)).membership g = true

theorem cut_iff (y : ChiefJob) (i : Index y) :
    ∀ g : (Native.original y.D y.covers y.main (atRow y i)).group, g ∈ (Native.original y.D y.covers y.main (atRow y i)).limit y.covers y.main (orbits y.D) ↔
      atomicTest y i g ∧ ∀ a, Physical.keptTest y.D g.val a :=
  original_limits y.D y.covers y.main (atRow y i)

def ReadsAtoms : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ g : ∀ b, stabilizerAt (y b) (i b),
      Scan.Table Γ (fun b => rowAct (y b) (i b) (g b)) →
      Num Γ (fun b => bit (atomicTest (y b) (i b) (g b)))

private theorem via_limit {G : Type} [Group G] (K L : Subgroup G) (g : G) (P : Prop)
    (h : g ∈ K ↔ P) (e : K = L) : bit P = bit (g ∈ L) := by
  subst L
  exact congrArg bit (propext h.symm)

theorem cut_bit (y : ChiefJob) (i : Index y) (g : stabilizerAt y i) :
    bit (atomicTest y i g ∧ ∀ a, Physical.keptTest y.D g.val a) = bit (g ∈ subgroupAt y i) :=
  via_limit ((Native.original y.D y.covers y.main (atRow y i)).limit y.covers y.main (orbits y.D))
    (subgroupAt y i) g _ (cut_iff y i g) rfl

theorem readCut (atoms : ReadsAtoms) : ReadsCut := by
  intro α Γ y h l i hi g hg
  have big := atoms y h l i hi g hg
  have rest := allKept h (fun b => (g b).val) hg
  apply (bit_and big rest).congr
  exact fun b => cut_bit (y b) (i b) (g b)

theorem render_restricted (atoms : ReadsAtoms) (read : ReadsBranch) : Renders :=
  render_rows (readCut atoms) read

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
