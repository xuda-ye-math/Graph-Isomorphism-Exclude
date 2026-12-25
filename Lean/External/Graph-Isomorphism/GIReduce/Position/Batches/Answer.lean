module

public import GIReduce.Position.Batches.Driver

@[expose] public section

/-!
# Applying the exact reduction to a generator coset

The relaxed answer can be empty. For a nonempty answer, use its own
generator list and the restricted faithful domain. Selection exists by
the small-support theorem. Every service on the indicated solvable
group gives the exact result and obeys the stated request bound.
-/

noncomputable section

namespace GI.Position.Batches.Family

open WreathAction GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

universe u v

variable {F V C L S P : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group L] [Group S]
  {G X : Type v} [Group G] [Fintype X] [DecidableEq X]
  {D : Context F H V C} {w : H →* Wreath G X} {t : ℕ}
  (A : Family D w t) (x y : V) (E : A.Choices x) (η : L →* H)

omit [Fintype X] [DecidableEq X] in
theorem local_bound [Finite H] (p : S →* L) (i : X) :
    Nat.card (localMap (positionMap w η p) i).range ≤ Nat.card (localMap w i).range := by
  have h : (localMap (positionMap w η p) i).range ≤ (localMap w i).range := by
    rintro _ ⟨s,rfl⟩
    exact ⟨⟨η (p s.val),s.property⟩,rfl⟩
  let : Finite (localMap w i).range := Finite.of_surjective _ (localMap w i).rangeRestrict_surjective
  exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)

variable [Fintype P] [DecidableEq P] [DecidableEq L]
  (R : Domain (w.comp η) P) (xs : List X) {n m : ℕ} (b : Basis (Fin n) F V)
  (a : Basis (Fin m) F C)

def Verified (D : Context F H V C) (t : ℕ) (c : GeneratorCoset L) : Prop :=
  let J := listGroup c.generators
  ∃ T : Domain.Selected (positionMap w η J.subtype) P t,
    ∀ service : ∀ q : LinearQuestion F T.T (End F V) P, q.Reply,
      let plan := recover x y η J.subtype c.rep (R.restrict J.subtype J.subtype_injective)
        T xs (internal c.generators) b a D
      let d := Nat.card P
      answers (plan.run service) = mixedSet (D.action.comap η) C x y ∧
        (plan.requests service).length ≤ 2^(245*Fintype.card X) ∧
        (∀ q ∈ plan.requests service, q.generators.length ≤ d*d ∧ q.dimension = n*n ∧
          q.source.length = m*n ∧ q.target.length = m*n) ∧
        (∀ c, plan.run service = some c → c.generators.length ≤ d*d)

theorem restore_optional_for [Finite H] [Finite F]
    (base : A.scheme = .full → DoubleTest.{u,v})
    (hw : Function.Injective w) (hη : Function.Injective η)
    (ht : 0 < t) (hd : Fintype.card X ≤ 2^t)
    (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)
    (hx : ∀ i, i ∈ xs) (q : Option (GeneratorCoset L)) (hq : answers q = A.relaxed x y E η) :
    match q with
    | none => mixedSet (D.action.comap η) C x y = ∅
    | some c => Verified x y η R xs b a D t c := by
  cases q with
  | none => exact A.empty x y E η hq.symm
  | some c =>
    let J := listGroup c.generators
    let R' : Domain (positionMap w η J.subtype) P := R.restrict J.subtype J.subtype_injective
    obtain ⟨T⟩ := R'.exists_selected ht hd (fun i => (local_bound η J.subtype i).trans (hl i))
    refine ⟨T, fun service => ?_⟩
    have hr : RightSet J.subtype.range c.rep = A.relaxed x y E η := by
      rw [Subgroup.subtype_range]
      exact hq
    exact ⟨A.recover_correct_for x y E η J.subtype c.rep R' T xs (internal c.generators) b a
      service hx (internal_generated _) base hw hη J.subtype_injective hr,
      recover_size x y η J.subtype c.rep R' T xs (internal c.generators) b a service hx
        (internal_generated _)⟩

theorem restore_optional [Finite H] [Finite F] (base : DoubleTest.{u,v})
    (hw : Function.Injective w) (hη : Function.Injective η)
    (ht : 0 < t) (hd : Fintype.card X ≤ 2^t)
    (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)
    (hx : ∀ i, i ∈ xs) (q : Option (GeneratorCoset L)) (hq : answers q = A.relaxed x y E η) :
    match q with
    | none => mixedSet (D.action.comap η) C x y = ∅
    | some c => Verified x y η R xs b a D t c :=
  A.restore_optional_for x y E η R xs b a (fun _ => base) hw hη ht hd hl hx q hq

theorem restore_budget [Finite H] [Finite F]
    (hw : Function.Injective w) (hη : Function.Injective η)
    (ht : 0 < t) (hd : Fintype.card X ≤ 2^t)
    (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)
    (hx : ∀ i, i ∈ xs) (q : Option (GeneratorCoset L)) (hq : answers q = A.withBudget.relaxed x y E η) :
    match q with
    | none => mixedSet (D.action.comap η) C x y = ∅
    | some c => Verified x y η R xs b a D t c :=
  by
    have hb : A.withBudget.scheme = .full → DoubleTest.{u,v} := by
      intro h
      change Scheme.budget = Scheme.full at h
      contradiction
    have h := A.withBudget.restore_optional_for x y E η R xs b a hb hw hη ht hd hl hx q hq
    cases q <;> exact h

end GI.Position.Batches.Family
