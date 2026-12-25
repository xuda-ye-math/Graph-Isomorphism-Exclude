module

public import Isomorphism.LogSquared.CoordinateRAM.QuadraticInstalled
public import GIReduce.Bound.Quartic.Inflation.Transport.Orbit

@[expose] public section

/-! # Recover the original ordered stabilizer list from a diagonal alignment -/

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

abbrev rowAct := y.act.comp (restriction y i)
abbrev initialRows := firstGenerators y.D y.covers y.main (atRow y i)

private theorem diagonal {G : Type} [Group G] {m : ℕ} (s : List G)
    (ρ : GI.RightAction G (Fin m)) (a : Fin m) :
    Solvable.generators (Align.onList s ρ a a) = GI.Sift.stabilizerList ρ a s := by
  unfold Align.onList
  cases h : (GI.Sift.orbitReps ρ a s).find? (fun g => decide (ρ.act a g = a)) with
  | none =>
    have bad := List.find?_eq_none.mp h 1 (GI.Sift.orbitReps_one ρ a s)
    exact False.elim (bad (decide_eq_true (ρ.act_one a)))
  | some g => rfl

theorem rowList :
    (initialRows y i).map (rowAct y i) =
      (Solvable.generators (lift y i i)).map y.act := by
  let _ := Classical.typeDecidableEq (family y).I
  have same : GI.Sift.SameOrbitTests (family y).labels (action y)
      (atRow y i) i y.N.gens := by
    intro g _ r _
    rw [← (family y).relabel_eq (atRow y) i g,← (family y).relabel_eq (atRow y) i r]
    exact (atRow y).injective.eq_iff
  rw [lift,diagonal,← same.stabilizerList_eq]
  unfold initialRows firstGenerators stabRows
  rw [List.map_pmap]
  exact List.pmap_eq_map (f := ⇑y.act) _

end

theorem rowGenerators {y : α → ChiefJob} (h : ChartData Γ y) (l : Columns Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val)) :
    PermList Γ (fun b => (initialRows (y b) (i b)).map (rowAct (y b) (i b))) := by
  have w := Solvable.parts (fun b => (y b).act) (fun b => lift (y b) (i b) (i b))
    h.data.degree (transporterWord h l i i hi hi)
  exact Word.congr w.1 fun b => congrArg (Codec.permutation _).list.put
    (rowList (y b) (i b)).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
