module

public import Isomorphism.LogSquared.LightRAM.Elements

@[expose] public section

/-! # Passing the two compact generator lists to a descendant -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)

open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open EqualizerRAM

namespace Job

variable (x : Job) (j : x.Index)

abbrev rowsIndex : x.N.Rows := x.z.p

abbrev childR := x.N.R.child x.z.p j
abbrev childAmb := ambient (x.childR j) x.B.v
abbrev childAct := EqualizerRAM.actual (x.childR j) x.B.v
abbrev childDomain := (x.childR j).domain.restrict _ (x.childR j).injective

abbrev ambientParent := Child.parent x.N.R x.B.v x.z.p j
abbrev actualParent := Child.projected x.N.R x.B.v x.z.p j

theorem retained_images : (x.N.R.retainedGenerators (x.row j)).map (x.ambientParent j) =
    (x.supported (x.N.A.kept (x.row j))).map x.amb := by
  erw [Presentation.retainedGenerators,List.map_map]
  let Y := x.N.A.complement (x.row j)
  have eq : ⇑(x.ambientParent j) ∘ ⇑(x.N.A.retainedEquiv (x.row j)).toMonoidHom =
      ⇑(x.amb.comp Y.subtype) := by
    funext g
    exact congrArg (fun z : Y => x.amb z.val)
      ((x.N.A.retainedEquiv (x.row j)).symm_apply_apply g)
  erw [eq]
  exact Prime.internal_map x.amb _ _ _

end Job

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

namespace Visible

open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} (h : Visible aux Γ x)
include h

variable (j : ∀ i, (x i).Index) (u : Shown Γ (fun i => board (x i).x)
    (fun i => (x i).row (j i)))
include u

theorem child :
    Exposed Γ (fun i => (x i).childR (j i)) (fun i => (x i).B.v) :=
  h.exposed.child (fun i => (x i).z.p) j (Cover.listed (a := fun i => (x i).x) (h.colors.kept u))

theorem ambientStep :
    PermList Γ (fun i => ((x i).childR (j i)).ambient.map ((x i).childAmb (j i))) := by
  let R := fun i => (x i).childR (j i)
  let s := fun i => (x i).N.R.retainedGenerators ((x i).row (j i))
  have u₁ : PermList Γ (fun i => (s i).map ((x i).ambientParent (j i))) :=
    Word.congr (h.independent _ u) (fun i =>
      congrArg (Codec.permutation _).list.put ((x i).retained_images (j i)).symm)
  have u₂ := (h.exposed.descend (fun i => (x i).z.p) j
    (Cover.listed (a := fun i => (x i).x) (h.colors.kept u))).list s u₁
  let : ∀ i, DecidableEq ((x i).N.A.shrink ((x i).row (j i))).ambient :=
    fun i => ((x i).N.A.shrink ((x i).row (j i))).ambientEq
  exact SelectionRAM.compact (Γ := Γ)
    (S := fun i => ((x i).N.A.shrink ((x i).row (j i))).ambient)
    (P := fun i => (x i).B.P) (fun i => (R i).domain.action)
    (fun i => (R i).domain.points) (fun i => (x i).childAmb (j i))
    (fun i => (R i).domain.injective) (fun i => (R i).domain.complete)
    (fun i => ambient_faithful (R i) (x i).B.v) (h.child j u).degree s u₂

set_option maxHeartbeats 2400000 in
theorem actualStep
    (raw : PermList Γ (fun i => ((x i).N.A.projectedGenerators (x i).N.η (x i).z.p
      (j i) (x i).N.R.actual (x i).N.R.actual_top).map ((x i).actualParent (j i)))) :
    PermList Γ (fun i => ((x i).childR (j i)).actual.map ((x i).childAct (j i))) := by
  let R := fun i => (x i).N.R.reduce (x i).z.p (j i)
  let d := fun i => (R i).domain.restrict _ (R i).injective
  let s := fun i => (x i).N.A.projectedGenerators (x i).N.η (x i).z.p
    (j i) (x i).N.R.actual (x i).N.R.actual_top
  have u₂ := (h.exposed.descendActual (fun i => (x i).z.p) j
    (Cover.listed (a := fun i => (x i).x) (h.colors.kept u))).list s raw
  let : ∀ i, DecidableEq ((x i).N.A.retainedGroup (x i).N.η (x i).z.p (j i)) :=
    fun i => (R i).actualEq
  have compressed := SelectionRAM.compact (Γ := Γ)
    (S := fun i => (x i).N.A.retainedGroup (x i).N.η (x i).z.p (j i))
    (P := fun i => (x i).B.P) (fun i => (d i).action)
    (fun i => (d i).points) (fun i => EqualizerRAM.actual (R i) (x i).B.v)
    (fun i => (d i).injective) (fun i => (d i).complete)
    (fun i => actual_faithful (R i) (x i).B.v) (h.child j u).degree s u₂
  exact compressed

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
