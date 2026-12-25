module

public import GIReduce.Auxiliary.SingleExponential.Components.Table

@[expose] public section

/-!
# Non-full answers on the current subgroup

An independent rectangle test can cut the labels even when its
permitted endpoint matrices do not agree with other rectangles.
Only containment is used when transferring such a cut to the frame.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W]

open GI.FiniteAlgebra.Transport GI.Auxiliary.SingleExponential.Recursion

structure Nonfull (S : Set G) where
  answer : Option (GeneratorCoset G)
  contains : S ⊆ answers answer
  proper : answers answer ≠ Set.univ

def Nonfull.weaken {S T : Set G} (a : Nonfull S) (h : T ⊆ S) : Nonfull T :=
  ⟨a.answer,h.trans a.contains,a.proper⟩

def Orbit.restrict {P R : Family F G W} (o : Orbit P R) (x y : W)
    (hn : o.joint x y ≠ Set.univ) (r : o.Cells x y)
    {s : ℕ} (b : Tables.Answer G) (hb : (o.input x y r).Good s b) :
    Nonfull (solutions P R x y) where
  answer := b
  contains := (o.keeps x y).trans (o.solved x y r hb).symm.subset
  proper := fun h => hn ((o.solved x y r hb).symm.trans h)

variable {q : Instance} {C : ℕ} {B : History C} (x : Frame B q)

abbrev current := {g : x.K | g.val * x.z ∈ q.T}

theorem strict (l : List x.K) (r : x.K) (h : RightSet (listGroup l) r ≠ Set.univ) :
    listGroup (l.map x.K.subtype) < x.K := by
  have hlt : listGroup l < ⊤ := lt_top_iff_ne_top.mpr fun he => h
    (Set.eq_univ_of_forall fun g => he.symm ▸ Subgroup.mem_top (g * r⁻¹))
  have hm := (Subgroup.map_lt_map_iff_of_injective x.K.subtype_injective).mpr hlt
  rw [listGroup_map]
  rwa [Subgroup.map_top,Subgroup.subtype_range] at hm

def returnTo (a : Nonfull (current x)) : x.Restriction := by
  obtain ⟨a,contains,proper⟩ := a
  cases a with
  | none =>
    refine .empty ?_
    rw [← q.restore]
    exact Set.eq_empty_of_subset_empty ((Set.image_mono contains).trans (Set.image_empty _).le)
  | some b =>
    refine .proper (b.generators.map x.K.subtype) (b.rep.val * x.z)
      (strict x _ b.rep proper) ((mul_mem_rightSet ..).mpr b.rep.property) ?_
    rw [← q.restore]
    have h := Set.image_mono (f := fun g : x.K => g.val * x.z) contains
    exact h.trans (GI.FiniteAlgebra.Dispatch.Result.shift_exact x.K.subtype x.z (some b)).symm.subset

end GI.Auxiliary.SingleExponential.Components
