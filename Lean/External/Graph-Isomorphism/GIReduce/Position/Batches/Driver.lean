module

public import GITheory.Position.Batches.Source
public import GIReduce.Position.Batches.Domain
public import GIReduce.Position.Batches.Exact
public import GIReduce.Position.Batches.Mixed

@[expose] public section

/-!
# Recovering the exact mixed answer from the relaxed cells

The source-stabilizer property is proved from the cells. There is no
assumption that the relaxed group acts trivially on a cyclic space. The
permutation degree is that of the supplied faithful domain. The linear
requests act on endomorphisms and preserve the entire solution coset.
-/

noncomputable section

namespace GI.Position.Batches.Family

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite

universe u v

variable {F V C L S P : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group L] [Group S]
  {G X : Type v} [Group G] [Fintype X] [DecidableEq X]
  {D : Context F H V C} {w : H →* Wreath G X} {t : ℕ}
  (A : Family D w t) (x y : V) (E : A.Choices x) (η : L →* H) (p : S →* L) (z : L)

omit [Fintype X] in
theorem includes : mixedSet (D.action.comap η) C x y ⊆ A.relaxed x y E η :=
  fun g h => A.contains x y E η g h

omit [Fintype X] in
theorem empty (h : A.relaxed x y E η = ∅) : mixedSet (D.action.comap η) C x y = ∅ :=
  Set.eq_empty_of_subset_empty ((A.includes x y E η).trans h.le)

variable [Fintype P] [DecidableEq P] [DecidableEq S] (R : Domain (positionMap w η p) P)
  (T : Domain.Selected (positionMap w η p) P t) (xs : List X) (s : List S)
  {n m : ℕ} (b : Basis (Fin n) F V) (a : Basis (Fin m) F C)

def recover (D : Context F H V C) : Query
    (LinearQuestion.Reply (F := F) (H := T.T) (V := End F V) (P := P))
    (Option (GeneratorCoset L)) :=
  T.plan R.action R.points R.injective R.complete (D.action.comap η) b
    (cyclicRows a x) (cyclicRows a y) p z s (R.compute xs s t)

variable (service : ∀ q : LinearQuestion F T.T (End F V) P, q.Reply)
    (hx : ∀ i, i ∈ xs) (hs : listGroup s = ⊤)

include hx hs

theorem recover_size :
    let plan := recover x y η p z R T xs s b a D
    let d := Nat.card P
    (plan.requests service).length ≤ 2^(245*Fintype.card X) ∧
      (∀ q ∈ plan.requests service, q.generators.length ≤ d*d ∧ q.dimension = n*n ∧
        q.source.length = m*n ∧ q.target.length = m*n) ∧
      (∀ c, plan.run service = some c → c.generators.length ≤ d*d) := by
  have hk := R.compute_correct (t := t) xs s hx hs
  refine ⟨T.plan_count _ _ _ _ _ _ _ _ _ _ _ _ _ hs hk,?_,fun _ h =>
    T.plan_length _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩
  intro q hq
  rw [recover, Selection.plan_requests] at hq
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
  simpa only [cyclicRows_length] using T.question_size R.action R.points R.injective R.complete
    (D.action.comap η) b (cyclicRows a x) (cyclicRows a y) p z r

theorem recover_correct_for [Finite H] [Finite F] (base : A.scheme = .full → DoubleTest.{u,v})
    (hw : Function.Injective w) (hη : Function.Injective η) (hp : Function.Injective p)
    (hr : RightSet p.range z = A.relaxed x y E η) :
    answers ((recover x y η p z R T xs s b a D).run service) =
      mixedSet (D.action.comap η) C x y := by
  let : FiniteDimensional F V := Module.Finite.of_basis b
  let : FiniteDimensional F C := Module.Finite.of_basis a
  have hc (g : L) (v : V) (r : C) :
      (D.action.comap η).act g (op r • v) = op r • (D.action.comap η).act g v :=
    D.commutes _ _ _
  have hsmall : SmallFix (positionMap w η p) (D.action.comap η) p C t x :=
    fun K hK hn ht => A.source_correction_for x y E η p z base hw hr.le K hn ht
  have hfix := kernel_fixes (positionMap w η p) (D.action.comap η) p a hc (hw.comp (hη.comp hp)) hsmall
  rw [recover, Selection.plan_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    (R.compute_correct xs s hx hs) hfix, ← mixedSet_eq _ a hc, hr]
  exact Set.inter_eq_self_of_subset_right (A.includes x y E η)

theorem recover_correct [Finite H] [Finite F] (base : DoubleTest.{u,v})
    (hw : Function.Injective w) (hη : Function.Injective η) (hp : Function.Injective p)
    (hr : RightSet p.range z = A.relaxed x y E η) :
    answers ((recover x y η p z R T xs s b a D).run service) =
      mixedSet (D.action.comap η) C x y :=
  A.recover_correct_for x y E η p z R T xs s b a service hx hs (fun _ => base) hw hη hp hr

end GI.Position.Batches.Family
