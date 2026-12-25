module

public import GIReduce.LogSquared.Coordinates.BlockOrbit
public import GIReduce.LogSquared.Coordinates.SignedLetters
public import GIReduce.LogSquared.Coordinates.ChartWidth

@[expose] public section

/-!
# Listed matrix lifts for every block, including the light alternating factors
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

open GI.Position.Batches

def alphabetGens (x : R.Light) : List (Perm (letters C x.val.val x.property)) :=
  (stabRows N.gens (RightAction.ofPerm C.activePerm) x.val.val).map
    (letterPerm C x.val.val x.property)

theorem alphabet_top (x : R.Light) :
    listGroup (R.alphabetGens x) = ambient x.val.val x.property := by
  rw [alphabetGens,listGroup_map,stabRows_generated _ _ _ N.generated,Subgroup.map_top]

def lightChart (x : R.Light) : LinearChart (R.LightGroup x) (R.lightWidth x) :=
  SignedLetters.chart (R.sets x.val.val x.property) _ (R.alphabetGens x) (R.alphabet_top x)

private theorem bottom {T : Type} [Group T] {K : Subgroup T} (h : K = ⊥) :
    Subsingleton K := by subst K; infer_instance

set_option maxHeartbeats 550000 in
theorem wholeChart (x : Whole C c main O) :
    LinearChart.At (WholeGroup c main O x) (localWeight C O (localKind C c main O x))
      (Cutoff.threshold N.action.weight) p := by
  let j := localKind C c main O x
  let y := O.embed j
  rcases (local_model C c main O x).1 with ⟨hw,hg⟩|⟨hl,⟨D⟩⟩
  · let _ := Classical.typeDecidableEq (WholeGroup c main O x)
    apply LinearChart.small _ hw (one_light _)
    exact bottom hg
  let f := toInner (MonoidHom.id (C.movingType y)) (C.movingAut_full y)
  have hf : Function.Injective f := fun _ _ he =>
    GI.Simple.conj_injective (congrArg Subtype.val he)
  let e : C.movingType y ≃* localLimit C O j :=
    (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hl.symm)
  exact LinearChart.defining D e

theorem blockChart (x : R.Blocks c main O) :
    LinearChart.At (R.Local c main O x) (R.weight c main O (.inl x))
      (Cutoff.threshold N.action.weight) p := by
  cases x with
  | inl i => exact ⟨R.lightChart i,fun h => (not_lt.mpr h (R.light i)).elim⟩
  | inr i => exact wholeChart c main O i

end Row

end Native
end

end GI.LogSquared.Coordinates

