module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Rows
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Pointwise
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Calls
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Answer

@[expose] public section

/-!
# A mixed node with one supplied relaxed coset

All subgroups retain the two-block numbering. The point action is
the suffix of this numbering, with the original order unchanged
through both successive subgroup restrictions.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

open GI.FiniteAlgebra (cyclicRows)

structure Patch where
  x : Prime.Job
  z : GeneratorCoset x.N.L

namespace Patch

variable (t : Patch)

abbrev S := listGroup t.z.generators
abbrev p := t.S.subtype
abbrev s := internal t.z.generators
abbrev u := t.x.act.comp t.p
abbrev D := t.x.N.branchDomain t.z
abbrev v := t.x.B.v
abbrev points := back t.D t.v
abbrev inclusion := t.x.N.η.comp t.p

instance dec : DecidableEq t.S :=
  let _ := t.x.N.R.actualEq
  inferInstanceAs (DecidableEq ↥(listGroup t.z.generators))

abbrev C := t.x.N.select t.x.a.S.ht t.x.z.property t.z
abbrev T := t.C.T
abbrev w := t.u.comp t.T.subtype
abbrev b := t.x.b
abbrev xs := t.x.N.R.positions
abbrev ps := t.D.points

theorem points_eq : t.points = t.x.points.comp t.inclusion := by
  change back (((t.x.N.R.domain.restrict t.x.N.η t.x.N.R.injective).restrict t.p
    t.S.subtype_injective)) t.v = _
  rw [back_restrict,back_restrict]
  rfl

theorem faithful : Function.Injective t.u :=
  (actual_faithful t.x.N.R t.x.B.v).comp t.S.subtype_injective

theorem faithfulT : Function.Injective t.w :=
  t.faithful.comp t.T.subtype_injective

abbrev view := SelectionRAM.view t.D.action t.D.injective t.v

abbrev ks := t.D.compute t.xs t.s t.x.B.t
abbrev tails := t.C.reps t.D.action t.ps t.D.injective t.D.complete t.s t.ks

abbrev ρ := t.x.N.D.action.comap t.x.N.η
abbrev rs := cyclicRows t.x.N.a t.x.N.x
abbrev ts := cyclicRows t.x.N.a t.x.N.y

abbrev question (r : t.S) :=
  t.C.question t.D.action t.ps t.D.injective t.D.complete t.ρ t.b t.rs t.ts t.p t.z.rep r

abbrev element (g : t.T) := t.inclusion g.val
abbrev tail (r : t.S) := t.x.N.η (t.p r * t.z.rep)

abbrev request (ord : Order.HasOrder t.x.a) (r : t.S) : LinearRAM.Request where
  p := t.x.B.p
  e := t.x.B.e
  unit := t.x.B.e_one
  G := t.T
  V := End (ZMod t.x.B.p) t.x.N.V
  P := t.x.B.P
  q := t.question r
  n := t.x.B.b
  v := t.v
  order := ord
  m := t.x.a.width
  u := t.w
  faithful := t.faithfulT

theorem question_act (ord : Order.HasOrder t.x.a) (r : t.S) :
    (t.request ord r).act = t.points.comp t.T.subtype := by
  change back (t.D.restrict t.T.subtype t.T.subtype_injective) t.v = _
  exact back_restrict _ _ _ _

abbrev reply (r : t.S) :=
  ((t.question r).effective (Coordinates.readBasis t.x.B.e)).answer

theorem equation (r : t.S) :
    (t.question r).target = t.x.N.D.action.shiftedRows t.b t.ts (t.tail r) := by
  change _ = GI.FiniteAlgebra.ProjectiveRight.endRows t.b
    (t.ts.map (t.x.N.D.action.act (t.x.N.η (t.p r * t.z.rep))⁻¹).toLinearMap)
  rw [← map_inv]
  rfl

end Patch

variable {α : Type}

structure Data (Γ : Formula.Context α) (t : α → Patch) : Prop where
  visible : Prime.Visible Γ (fun i => (t i).x)
  coset : Word Γ (fun i => Pullback.coset (t i).x.act (t i).z)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

