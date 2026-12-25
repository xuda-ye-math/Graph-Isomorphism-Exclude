module

public import GIReduce.LogSquared.Positions.TreeDualImageBuilt

@[expose] public section

/-!
# Project each actual comparison group onto its passive range and inherited positions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function
variable {I O P Z : Type} [Group P] {p r : ℕ} [Fact p.Prime]
    {B : O → PassiveFactor p r} (data : PassiveData P Z B)
    {T : I → Type} [∀ i, Group (T i)] (b : ∀ i, Piece (T i) p r)
    {m : ℕ} {α : Type} (j : Cyclic (ZMod p) (nextGroup b P) m α)

def childPass := (MonoidHom.fst _ _).comp j.incl

def childRead (i : I) : j.H →* (b i).tag.pair.position :=
  (Pi.evalMonoidHom _ i).comp ((MonoidHom.snd _ _).comp j.incl)

def childNamed := naturalNamed b (childRead b j)

def childData : PassiveData (childPass b j).range Z B :=
  restrictPassive data _ (childPass b j).range.subtype_injective

theorem child_joint (g : j.H) (hg : (childPass b j).rangeRestrict g = 1)
    (hx : ∀ i, childRead b j i g = 1) : g = 1 := by
  apply j.injective
  rw [map_one]
  exact Prod.ext (congrArg Subtype.val hg) (funext hx)

theorem child_labels :
    Labels (childNamed b j) (childPass b j).rangeRestrict (childRead b j) :=
  natural_labels _ _ _ (child_joint b j)

theorem child_actual :
    Labels (childNamed b j) (childPass b j).rangeRestrict (actual (childRead b j)) := by
  refine ⟨fun g hg hx => child_joint b j g hg (fun i => congrArg Subtype.val (hx i)),?_⟩
  intro i g hg
  exact mem_center_iff.mpr fun y => Subtype.ext
    (mem_center_iff.mp ((child_labels b j).central i g hg) y.val)

theorem child_square [Fintype I] :
    (childNamed b j).squareCost = ∑ i, (b i).weight := named_charge _ _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

