module

public import GIReduce.Auxiliary.SingleExponential.Forest.History
public import GIReduce.Auxiliary.SingleExponential.Recursion.Normal
public import GITheory.Auxiliary.SingleExponential.Forest.Product

@[expose] public section

/-!
# Displaying independent factors in the input group

Restrict each original generator on the indicated subset of letters.
The reverse table uses the same generator masked by the identity off
the subset. Both tables retain the supplied order, including repetitions.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest

open Equiv Recursion GI.Position.Batches.Mixed

variable {q : Instance} {I : Type} {x : Frame history q}

def actionEquiv (x : Frame history q) : x.K ≃* group x :=
  x.K.equivMapOfInjective q.π q.D.inj

structure Display (x : Frame history q) (I : Type) where
  D : Domains (group x) I
  series : Series (group x)

namespace Display

def positions (q : Instance) (U : Finset q.X) :
    U ≃ Fin (q.D.letters.inside U).length where
  toFun a := ⟨_,List.idxOf_lt_length_of_mem ((q.D.letters.mem_inside _ _).mpr a.property)⟩
  invFun i := ⟨(q.D.letters.inside U).get i,
    (q.D.letters.mem_inside _ _).mp (List.get_mem _ _)⟩
  left_inv a := Subtype.ext (List.idxOf_get
    (List.idxOf_lt_length_of_mem ((q.D.letters.mem_inside _ _).mpr a.property)))
  right_inv i := Fin.ext (List.get_idxOf (q.D.letters.inside_nodup U) i)

def number (q : Instance) (U : Finset q.X) : U ≃ Fin U.card :=
  (positions q U).trans (finCongr (q.D.letters.inside_length _))

variable (d : Display x I)

def e : d.D.Numbering := fun i => number q (d.D.block i)

theorem rank (i : I) (a : d.D.block i) :
    (d.e i a).val = (q.D.letters.inside (d.D.block i)).idxOf a.val := rfl

theorem unrank (i : I) (j : Fin (d.D.block i).card) :
    ((d.e i).symm j).val = (q.D.letters.inside (d.D.block i))[j.val]'(by
      rw [q.D.letters.inside_length]
      exact j.isLt) := rfl

variable [Fintype I]

abbrev parts : Parts x.K q.degree I where
  n i := (d.D.block i).card
  positive := d.D.positive
  H i := (d.D.act d.e i).range
  split := (actionEquiv x).trans (d.D.split d.e)
  series := d.D.series d.e d.series
  sum := d.D.sum

def restrict (i : I) : x.K →* d.parts.H i :=
  (d.D.act d.e i).rangeRestrict.comp (actionEquiv x).toMonoidHom

theorem restrict_apply (i : I) (g : x.K) : d.restrict i g = d.parts.split g i := rfl

theorem restrict_onto (i : I) : Function.Surjective (d.restrict i) :=
  (d.D.act d.e i).rangeRestrict_surjective.comp (actionEquiv x).surjective

theorem on_domain (i : I) (g : x.K) (a : d.D.block i) :
    (d.restrict i g).val (d.e i a) =
      d.e i ⟨q.π g.val a.val,((d.D.independent i).fixed _ (actionEquiv x g).property
        a.val).mpr a.property⟩ :=
  d.D.act_apply d.e i (actionEquiv x g) a

def generators (i : I) := x.localList.map (d.restrict i)

theorem generated (i : I) : listGroup (d.generators i) = ⊤ := by
  rw [generators,listGroup_map,x.local_top,Subgroup.map_top_of_surjective _ (d.restrict_onto i)]

theorem length (i : I) : (d.generators i).length = x.l.length := by
  rw [generators,List.length_map,← x.local_map,List.length_map]

def tables (i : I) := x.localList.map fun g => (g,d.restrict i g)

theorem table_source (i : I) : (d.tables i).map Prod.fst = x.localList := by
  simp [tables,Function.comp_def]

theorem table_target (i : I) : (d.tables i).map Prod.snd = d.generators i := by
  rw [tables,List.map_map]
  rfl

variable [DecidableEq I]

def lift (i : I) : d.parts.H i →* x.K :=
  d.parts.split.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun j => d.parts.H j) i)

theorem split_lift (i : I) (a : d.parts.H i) :
    d.parts.split (d.lift i a) = Pi.mulSingle i a :=
  d.parts.split.apply_symm_apply _

theorem right_inverse (i : I) (a : d.parts.H i) : d.restrict i (d.lift i a) = a := by
  rw [d.restrict_apply,d.split_lift,Pi.mulSingle_eq_same]

theorem masked (i : I) (g : x.K) :
    actionEquiv x (d.lift i (d.restrict i g)) = d.D.isolate i (actionEquiv x g) := by
  apply d.D.injective d.e
  change d.parts.split (d.lift i (d.restrict i g)) = _
  rw [d.split_lift]
  funext j
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same]
    exact Subtype.ext (d.D.act_isolate d.e i (actionEquiv x g)).symm
  rw [Pi.mulSingle_eq_of_ne h]
  exact Subtype.ext (d.D.act_other d.e (Ne.symm h) (actionEquiv x g)).symm

theorem lift_in (i : I) (g : x.K) {a : q.X} (ha : a ∈ d.D.block i) :
    q.π (d.lift i (d.restrict i g)).val a = q.π g.val a := by
  change (actionEquiv x (d.lift i (d.restrict i g))).val a = _
  rw [d.masked]
  exact mask_in ((d.D.independent i).fixed _ (actionEquiv x g).property) ha

theorem lift_out (i : I) (g : x.K) {a : q.X} (ha : a ∉ d.D.block i) :
    q.π (d.lift i (d.restrict i g)).val a = a := by
  change (actionEquiv x (d.lift i (d.restrict i g))).val a = _
  rw [d.masked]
  exact mask_out ((d.D.independent i).fixed _ (actionEquiv x g).property) ha

def lifts (i : I) := (d.generators i).map fun a => (a,d.lift i a)

theorem lift_source (i : I) : (d.lifts i).map Prod.fst = d.generators i := by
  simp [lifts,Function.comp_def]

theorem lift_target (i : I) : (d.lifts i).map Prod.snd = (d.generators i).map (d.lift i) := by
  rw [lifts,List.map_map]
  rfl

end Display
end GI.Auxiliary.SingleExponential.Forest
