module

public import GIReduce.Auxiliary.SingleExponential.Projection.Side

@[expose] public section

/-!
# Returning a single projected answer to its original translate

Map the child generators into the frame, append the complementary
masked generators, and apply the old tail to the representative. The
resulting list generates exactly the preimage, even with repetitions.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Recursion.Parts

open GI.FiniteAlgebra GI.Position.Batches
open Equiv
open GI.FiniteAlgebra.Transport Normalization

variable {K I : Type} [Group K] [Fintype I] [DecidableEq I] {s : ℕ}
    (p : Parts K s I) (d : Finset I)

def expand (l : List K) (a : List (p.block d)) :=
  a.map (p.block d).subtype ++ (l.map (p.mask dᶜ)).map (p.block dᶜ).subtype

theorem expanded {l : List K} (hl : listGroup l = ⊤) (a : List (p.block d)) :
    listGroup (p.expand d l a) = (listGroup a).comap (p.mask d) := by
  rw [expand,listGroup_append,listGroup_map,listGroup_map,p.masked_top _ hl,
    Subgroup.map_top,Subgroup.subtype_range]
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨z,hz,rfl⟩
      change p.mask d z.val ∈ listGroup a
      rwa [p.fixed]
    intro g hg
    have e := p.erased dᶜ ⟨g,hg⟩
    rw [compl_compl] at e
    change p.mask d g ∈ listGroup a
    rw [show p.mask d g = 1 from e]
    exact (listGroup a).one_mem
  intro g hg
  have h1 : (p.mask d g).val ∈ (listGroup a).map (p.block d).subtype :=
    ⟨p.mask d g,hg,rfl⟩
  have h2 := (p.mask dᶜ g).property
  rw [← p.split_mul d g]
  exact Subgroup.mul_mem_sup h1 h2

variable {q : Instance} {C : ℕ} {B : History C} {x : Frame B q}
    (p : Parts x.K q.degree I) (d : Finset I)

def lifted (a : List (p.block d)) :=
  (p.expand d x.localList a).map x.K.subtype

theorem lifted_eq (a : List (p.block d)) :
    listGroup (p.lifted d a) = ((listGroup a).comap (p.mask d)).map x.K.subtype := by
  rw [lifted,listGroup_map,p.expanded d x.local_top]

theorem proper_lift (a : List (p.block d)) (u : p.block d)
    (h : RightSet (listGroup a) u ≠ Set.univ) : listGroup (p.lifted d a) < x.K := by
  rw [p.lifted_eq]
  refine lt_of_le_not_ge (Subgroup.map_subtype_le _) ?_
  intro e
  apply h
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨w,hw⟩ := p.onto d (g*u⁻¹)
  have hh : w ∈ (listGroup a).comap (p.mask d) :=
    (Subgroup.mem_map_iff_mem x.K.subtype_injective).mp (e w.property)
  rw [mem_rightSet,← hw]
  exact hh

theorem covers_lift (a : List (p.block d)) (u : p.block d)
    (g : x.K) (h : p.mask d g ∈ RightSet (listGroup a) u) :
    g.val*x.z ∈ RightSet (listGroup (p.lifted d a)) (u.val.val*x.z) := by
  rw [mem_rightSet,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,p.lifted_eq]
  refine ⟨g*u.val⁻¹,?_,rfl⟩
  change p.mask d (g*u.val⁻¹) ∈ listGroup a
  rw [map_mul,map_inv,p.fixed]
  exact h

def decode {S : Set (p.block d)} (proper : S ≠ Set.univ)
    (covers : p.mask d '' {g : x.K | g.val * x.z ∈ q.T} ⊆ S)
    (a : Output S) : x.Restriction := by
  obtain ⟨a,he,_⟩ := a
  cases a with
  | none =>
    refine .empty ?_
    rw [← q.restore]
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨g,hg,rfl⟩
    exact Set.notMem_empty _ (he.symm ▸ covers ⟨g,hg,rfl⟩)
  | some z =>
    change RightSet (listGroup z.generators) z.rep = S at he
    refine .proper (p.lifted d z.generators) (z.rep.val.val*x.z)
      (p.proper_lift d _ z.rep (he.symm ▸ proper))
      ((mul_mem_rightSet _ _ _).mpr z.rep.val.property) ?_
    rw [← q.restore]
    rintro _ ⟨g,hg,rfl⟩
    exact p.covers_lift d _ _ g (he.symm ▸ covers ⟨g,hg,rfl⟩)

end GI.Auxiliary.SingleExponential.Recursion.Parts
