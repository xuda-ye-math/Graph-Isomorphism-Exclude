module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionInput

@[expose] public section

/-! # Keep the original numbering after both subgroup restrictions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
open Native.PreSource GI.FiniteAlgebra.Transport
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
    [Fintype (Whole C c main (orbits C))]
    {n : ℕ} (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (hd : N.dimension ≤ n) (t q : ℕ) (ht : 0 < t)
    (B : Requests C c main hs t q)


variable {m : ℕ} (u : N.G →* Perm m) (view : Affine.Descent.View N u)
    (x : N.VectorPair)


abbrev restrictedPerm :=
  (u.comp (Native.original C c main a).group.subtype).comp (Native.cut C c main a).subtype

def pack : Affine.Correction.Task :=
  let _ := C.fieldEquality
  let T := PreSource.supplied C c main hs a
  let L := projective C c main a hs t q B x
  { p := p
    P := P
    H := Native.cut C c main a
    Y := (N.domain.restrict (Native.original C c main a).group).restrict (Native.cut C c main a)
    m := m
    act := restrictedPerm C c main a u
    number := view.e
    order := by
      change N.points.dedup.map view.e = List.finRange m
      have nd : N.points.Nodup := List.Nodup.of_map view.e (by
        rw [view.points]
        exact List.nodup_finRange _)
      rw [List.dedup_eq_self.mpr nd,view.points]
    numbered := congrArg (fun f => restrictedPerm C c main a f) view.numbered
    F := N.powerBase.K
    k := N.scalarDegree
    B := C.scalarBasis
    V := (joined C c main).W a
    n := T.size
    e := T.basis
    ρ := restrictedAction C c main a
    left := value C c main a x.source
    right := value C c main a x.target
    reply := L.answer
    valid := L.correct }

theorem pack_reply :
    (pack C c main a hs t q B u view x).reply =
      (projective C c main a hs t q B x).answer := rfl

abbrev branchResult :=
  branch C c main a (PreSource.ready C c main hs a)
    (PreSource.supplied C c main hs a) (PreSource.chartsAt C c main hs a) (B a)
    (value C c main a x.source) (value C c main a x.target)

theorem single_eq :
    PreSource.single C c main a hs hd t q B x =
      (branchResult C c main a hs t q B x).answer := by
  unfold PreSource.single GenuineRow.item PreSource.restrictedQuery Native.corrected
    Dispatch.Result.relax branchResult value
  dsimp only

def restored :=
  let _ := C.fieldEquality
  LineCorrection.recover (restrictedAction C c main a) (PreSource.supplied C c main hs a).basis
    ((N.domain.restrict (Native.original C c main a).group).restrict (Native.cut C c main a))
    C.scalarBasis (value C c main a x.source) (value C c main a x.target)
    (projective C c main a hs t q B x)

theorem pack_eq :
    (pack C c main a hs t q B u view x).answer =
      (restored C c main a hs t q B x).answer := by
  unfold Affine.Correction.Task.answer pack restored LineCorrection.recover
  rfl

theorem pack_answer :
    (pack C c main a hs t q B u view x).answer =
      PreSource.single C c main a hs hd t q B x := by
  refine (pack_eq C c main a hs t q B u view x).trans (Eq.trans ?_
    (single_eq C c main a hs hd t q B x).symm)
  have e := branch_answer C c main a (PreSource.ready C c main hs a)
    (PreSource.supplied C c main hs a) (PreSource.chartsAt C c main hs a) (B a)
    (value C c main a x.source) (value C c main a x.target)
  exact e.symm

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
