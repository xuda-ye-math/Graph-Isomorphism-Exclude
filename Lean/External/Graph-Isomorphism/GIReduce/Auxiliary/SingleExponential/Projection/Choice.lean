module

public import GIReduce.Auxiliary.SingleExponential.Projection.Strict

@[expose] public section

/-!
# Selecting the strict cut in displayed factor order

First find a factor with a nonscalar masked generator. If there is
none, every label is scalar. Otherwise the left cyclic space of the
smaller candidate determines which cut to use.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite
open Recursion

variable {F V A B : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]
    {K I : Type} [Group K] [Fintype I] [DecidableEq I] {s : ℕ}

variable (P : Pair F K V A B) (p : Parts K s I) (d : Finset I)
    (l : List K) (hl : listGroup l = ⊤)

def displayed : Lifts (P.D.action.comap (p.block d).subtype) where
  one := (P.D.pull (p.block d).subtype).one
  pairs := l.map fun g => (p.mask d g,rowUnit (P.D.action.act (p.mask d g).val))
  top := by rw [List.map_map]; exact p.masked_top d hl
  valid := by
    intro t ht
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨1,fun x => by rw [Units.val_one,one_smul]; rfl⟩

theorem displayed_labels :
    (displayed P p d l hl).pairs.map Prod.fst = l.map (p.mask d) := by
  rw [displayed,List.map_map]
  rfl

def split : Cut P p d := ⟨displayed P p d l hl,displayed P p dᶜ l hl⟩

include hl in
theorem all_scalar_iff : p.block d ≤ scalars P.D.action ↔
    ∀ g ∈ l, (p.mask d g).val ∈ scalars P.D.action := by
  refine ⟨fun h g _ => h (p.mask d g).property,?_⟩
  intro h
  have le : listGroup (l.map (p.mask d)) ≤ (scalars P.D.action).comap (p.block d).subtype := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
    exact h g hg
  rw [p.masked_top d hl] at le
  exact fun g hg => le (Subgroup.mem_top (⟨g,hg⟩ : p.block d))

theorem masked_insert (g : K) {i : I} (hi : i ∉ d) :
    (p.mask (insert i d) g).val = (p.mask {i} g).val * (p.mask d g).val := by
  apply p.split.injective
  funext j
  rw [map_mul,Pi.mul_apply,p.component,p.component,p.component]
  by_cases h : j = i
  · subst j
    simp [hi]
  simp [h]

theorem all_scalar (h : ∀ i, p.block {i} ≤ scalars P.D.action) : scalars P.D.action = ⊤ := by
  apply top_unique
  intro g _
  have e (t : Finset I) : (p.mask t g).val ∈ scalars P.D.action := by
    induction t using Finset.induction_on with
    | empty =>
      have he : (p.mask ∅ g).val = 1 := by
        apply p.split.injective
        funext i
        rw [p.component]
        simp
      exact he.symm ▸ (scalars P.D.action).one_mem
    | @insert i t hi ih =>
      rw [masked_insert p t g hi]
      exact (scalars P.D.action).mul_mem (h i (p.mask {i} g).property) ih
  have eq : (p.mask Finset.univ g).val = g := by
    apply p.split.injective
    funext i
    rw [p.component]
    simp
  exact eq ▸ e Finset.univ

variable {k : ℕ} (p : Parts K s (Fin k)) (small : ∀ i, 12 * p.n i ≤ s)

open Classical in
def active := (List.finRange k).find? fun i => decide (¬ p.block {i} ≤ scalars P.D.action)

theorem inactive (h : active P p = none) : scalars P.D.action = ⊤ := by
  classical
  apply all_scalar P p
  intro i
  unfold active at h
  simpa using (List.find?_eq_none.mp h i (List.mem_finRange i))

theorem nonscalar {i : Fin k} (h : active P p = some i) : ¬ p.block {i} ≤ scalars P.D.action := by
  classical
  unfold active at h
  simpa using List.find?_some h

variable (x : V)

structure Selection where
  mask : Finset (Fin k)
  balanced : p.Balanced mask
  strict : (split P p mask l hl).Strict x

open Classical in
def select [Finite K] (i : Fin k) (h : ¬ p.block {i} ≤ scalars P.D.action) :
    Selection P l hl p x :=
  if e : (split P p (p.inner i small) l hl).firstSpace x = ⊤ then
    ⟨p.outer i small,p.outer_balanced i small,
      strict_outer p i small h (split P p _ l hl) (split P p _ l hl) x e⟩
  else ⟨p.inner i small,p.inner_balanced i small,Or.inl e⟩

end GI.Auxiliary.SingleExponential.Model
