module

public import GITheory.Auxiliary.SingleExponential.Projection.Joint
public import GIReduce.Auxiliary.SingleExponential.Projection.Nested
public import GIReduce.Auxiliary.Projection.Answer

@[expose] public section

/-!
# Independent projection on complementary masks

The product of the two genuine matrix groups maps onto the original
labels. A failed projection gives a necessary non-full question on
one of the true mask groups.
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

structure Cut (P : Pair F K V A B) (p : Parts K s I) (d : Finset I) where
  L : Lifts (P.D.action.comap (p.block d).subtype)
  R : Lifts (P.D.action.comap (p.block dᶜ).subtype)

namespace Cut

variable {P : Pair F K V A B} {p : Parts K s I} {d : Finset I} (c : Cut P p d)

abbrev left := first P c.L
abbrev right := second P c.R

theorem cross [Finite K] : Cross c.left.operators c.right.operators :=
  joint P c.L c.R (p.lifts_commute P.D.action disjoint_compl_right)

def relabel : c.L.group × c.R.group →* K :=
  (p.divide d).symm.toMonoidHom.comp (c.L.label.prodMap c.R.label)

theorem relabel_apply (g : c.L.group) (h : c.R.group) :
    c.relabel (g,h) = (c.L.label g).val * (c.R.label h).val := rfl

theorem split (g : c.L.group) (h : c.R.group) :
    p.divide d (c.relabel (g,h)) = (c.L.label g,c.R.label h) :=
  (p.divide d).apply_symm_apply _

theorem onto : Function.Surjective c.relabel := by
  intro k
  obtain ⟨g,hg⟩ := c.L.onto (p.mask d k)
  obtain ⟨h,hh⟩ := c.R.onto (p.mask dᶜ k)
  exact ⟨(g,h),by rw [c.relabel_apply,hg,hh,p.split_mul]⟩

variable [Module.Finite F A] [Module.Finite F B] {x y : V}

theorem exact (x y : V) :
    c.left.solutions c.right x y = c.relabel ⁻¹' P.solutions x y :=
  solutions P c.L c.R x y

theorem empty (he : c.left.solutions c.right x y = ∅) :
    P.solutions x y = ∅ := by
  rw [c.exact] at he
  exact Set.eq_empty_of_forall_notMem fun k hk => by
    obtain ⟨t,rfl⟩ := c.onto k
    exact Set.notMem_empty t (he ▸ (show t ∈ c.relabel ⁻¹' P.solutions x y from hk))

theorem preimages {k : K} (hk : k ∈ P.solutions x y) :
    ∃ g h, (g,h) ∈ c.left.solutions c.right x y ∧
      c.L.label g = p.mask d k ∧ c.R.label h = p.mask dᶜ k := by
  obtain ⟨⟨g,h⟩,rfl⟩ := c.onto k
  refine ⟨g,h,by rw [c.exact]; exact hk,?_⟩
  have e := (c.split g h).symm
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

variable {n : ℕ}

abbrev Left (x y : V) (n : ℕ) :=
  Branch c.left x (Prod.fst '' c.left.solutions c.right x y) n

abbrev Right (x y : V) (n : ℕ) :=
  Branch c.right x (Prod.snd '' c.left.solutions c.right x y) n

def onLeft (t : c.Left x y n) :=
  c.L.reduced A (P.D.pull (p.block d).subtype).commutes t.commute

def onRight (t : c.Right x y n) :=
  c.R.reduced B (P.other.pull (p.block dᶜ).subtype).commutes t.commute

omit [Module.Finite F B] in
theorem left_proper (t : c.Left x y n) :
    (c.onLeft t).solutions x t.target ≠ Set.univ :=
  c.L.proper A _ t.commute t.proper

omit [Module.Finite F A] in
theorem right_proper (t : c.Right x y n) :
    (c.onRight t).solutions x t.target ≠ Set.univ :=
  c.R.proper B _ t.commute t.proper

theorem left_covers (t : c.Left x y n) :
    p.mask d '' P.solutions x y ⊆ (c.onLeft t).solutions x t.target := by
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨g,h,hg,e,_⟩ := c.preimages hk
  rw [← e]
  exact (c.L.projected A _ t.commute x t.target).subset (t.covers ⟨(g,h),hg,rfl⟩)

theorem right_covers (t : c.Right x y n) :
    p.mask dᶜ '' P.solutions x y ⊆ (c.onRight t).solutions x t.target := by
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨g,h,hg,_,e⟩ := c.preimages hk
  rw [← e]
  exact (c.R.projected B _ t.commute x t.target).subset (t.covers ⟨(g,h),hg,rfl⟩)

end Cut

end GI.Auxiliary.SingleExponential.Model
