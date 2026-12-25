module

public import GIReduce.Table.Fixed.Projection

@[expose] public section

/-!
# The lifted chain has exactly the same factor prices

The executable construction uses only the homomorphism, computed
kernel and computed element lifts. The abstract factor isomorphisms
are used solely in the proofs of the structural properties.
-/

namespace GI.Tables.Fixed.Projection

open GI.Faithful GI.ChiefStep

variable {H P : Type} [Group H] [Group P] {d s b N : ℕ} {K U : Subgroup P}
    (D : Projection d s b H P)

def chain : {K : Subgroup P} → Chain P b K → Chain H s (K.comap D.project)
  | _, .top => .top
  | _, @Chain.step _ _ _ _ _ _ _ A tail => .step (D.factor A) (chain tail)

variable (c : Chain P b K)

theorem depth : (D.chain c).depth = c.depth := by
  induction c with
  | top => rfl
  | step A tail ih => rw [chain, Chain.depth, Chain.depth, ih]

theorem sizes : (D.chain c).sizes = c.sizes := by
  induction c with
  | top => rfl
  | @step B U _ _ A tail ih =>
    rw [chain, Chain.sizes, Chain.sizes, ih]
    by_cases h : IsMulCommutative (sectionGroup B U)
    · rw [ite_eq_left ((Pull.abelian D.project D.onto).mpr h), ite_eq_left h,
        Pull.order D.project D.onto]
    · rw [ite_eq_right (mt (Pull.abelian D.project D.onto).mp h), ite_eq_right h]

theorem short [K.Normal] (h : Factor.ShortPower K U N) :
    Factor.ShortPower (K.comap D.project) (U.comap D.project) N := by
  obtain ⟨T, g, hs, hp, a, ha, hl, ⟨e⟩⟩ := h
  exact ⟨T, g, hs, hp, a, ha, hl, ⟨(Pull.factor D.project D.onto K U).trans e⟩⟩

theorem narrow (h : c.narrow N) : (D.chain c).narrow N := by
  induction c with
  | top => trivial
  | step A tail ih =>
    rw [chain, Chain.narrow]
    rw [Chain.narrow] at h
    exact ⟨fun ha => D.short (h.1 (mt (Pull.abelian D.project D.onto).mpr ha)), ih h.2⟩

def liftChain (c : Chain P b ⊥) : Chain H s D.project.ker :=
  D.chain c

theorem lift_sizes (c : Chain P b ⊥) : (D.liftChain c).sizes = c.sizes := D.sizes c

theorem lift_narrow (c : Chain P b ⊥) (h : c.narrow N) : (D.liftChain c).narrow N :=
  D.narrow c h

end GI.Tables.Fixed.Projection
