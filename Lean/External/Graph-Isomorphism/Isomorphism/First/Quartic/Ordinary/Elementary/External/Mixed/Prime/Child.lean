module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Elements

@[expose] public section

/-!
# Restricting both generator lists to the ordered child
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)

open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open EqualizerRAM

namespace Job

variable (x : Job) (j : x.I)

abbrev rowsIndex : x.N.Rows := x.a.C.p

abbrev childR := x.N.R.child x.a.C.p j
abbrev childAmb := ambient (x.childR j) x.B.v
abbrev childAct := actual (x.childR j) x.B.v
abbrev childDomain := (x.childR j).domain.restrict _ (x.childR j).injective

abbrev ambientParent := Child.parent x.N.R x.B.v x.a.C.p j
abbrev actualParent := Child.projected x.N.R x.B.v x.a.C.p j

theorem retained_images : (x.N.R.retainedGenerators (x.batch j)).map (x.ambientParent j) =
    (x.supported (x.N.A.kept (x.batch j))).map x.amb := by
  erw [Presentation.retainedGenerators,List.map_map]
  let Y := x.N.A.complement (x.batch j)
  have eq : ⇑(x.ambientParent j) ∘ ⇑(x.N.A.retainedEquiv (x.batch j)).toMonoidHom =
      ⇑(x.amb.comp Y.subtype) := by
    funext g
    exact congrArg (fun z : Y => x.amb z.val)
      ((x.N.A.retainedEquiv (x.batch j)).symm_apply_apply g)
  erw [eq]
  exact internal_map x.amb _ _ _

end Job

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

namespace Visible

variable (h : Visible Γ x)
include h

variable (j : ∀ i, (x i).I) (u : Shown Γ (fun i => board (x i).a)
    (fun i => (x i).batch (j i)))
include u

theorem child :
    Exposed Γ (fun i => (x i).childR (j i)) (fun i => (x i).B.v) :=
  h.exposed.child (fun i => (x i).a.C.p) j (h.colors.retained j u)

theorem ambientStep :
    PermList Γ (fun i => ((x i).childR (j i)).ambient.map ((x i).childAmb (j i))) := by
  let R := fun i => (x i).childR (j i)
  let s := fun i => (x i).N.R.retainedGenerators ((x i).batch (j i))
  have u₁ : PermList Γ (fun i => (s i).map ((x i).ambientParent (j i))) :=
    Word.congr (h.independent _ u) (fun i =>
      congrArg (Codec.permutation _).list.put ((x i).retained_images (j i)).symm)
  have u₂ := (h.exposed.descend (fun i => (x i).a.C.p) j
    (h.colors.retained j u)).list s u₁
  let : ∀ i, DecidableEq ((x i).N.A.shrink ((x i).batch (j i))).ambient :=
    fun i => ((x i).N.A.shrink ((x i).batch (j i))).ambientEq
  exact SelectionRAM.compact (Γ := Γ)
    (S := fun i => ((x i).N.A.shrink ((x i).batch (j i))).ambient)
    (P := fun i => (x i).B.P) (fun i => (R i).domain.action)
    (fun i => (R i).domain.points) (fun i => (x i).childAmb (j i))
    (fun i => (R i).domain.injective) (fun i => (R i).domain.complete)
    (fun i => ambient_faithful (R i) (x i).B.v) (h.child j u).degree s u₂

set_option maxHeartbeats 800000 in
theorem actualStep
    (raw : PermList Γ (fun i => ((x i).N.A.projectedGenerators (x i).N.η (x i).a.C.p
      (j i) (x i).N.R.actual (x i).N.R.actual_top).map ((x i).actualParent (j i)))) :
    PermList Γ (fun i => ((x i).childR (j i)).actual.map ((x i).childAct (j i))) := by
  let R := fun i => (x i).N.R.reduce (x i).a.C.p (j i)
  let d := fun i => (R i).domain.restrict _ (R i).injective
  let s := fun i => (x i).N.A.projectedGenerators (x i).N.η (x i).a.C.p
    (j i) (x i).N.R.actual (x i).N.R.actual_top
  have u₂ := (h.exposed.descendActual (fun i => (x i).a.C.p) j
    (h.colors.retained j u)).list s raw
  let : ∀ i, DecidableEq ((x i).N.A.retainedGroup (x i).N.η (x i).a.C.p (j i)) :=
    fun i => (R i).actualEq
  have compressed := SelectionRAM.compact (Γ := Γ)
    (S := fun i => (x i).N.A.retainedGroup (x i).N.η (x i).a.C.p (j i))
    (P := fun i => (x i).B.P) (fun i => (d i).action)
    (fun i => (d i).points) (fun i => EqualizerRAM.actual (R i) (x i).B.v)
    (fun i => (d i).injective) (fun i => (d i).complete)
    (fun i => actual_faithful (R i) (x i).B.v) (h.child j u).degree s u₂
  exact compressed

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

