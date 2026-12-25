module

public import GIReduce.Algebra.Finite.Solve
public import GITheory.Algebra.Finite.Cancellation

@[expose] public section

/-!
# Cutting projections in a finite semisimple ring

Every pass uses one scan of the supplied spanning list and one solve in
the supplied coordinates. Both lists may be redundant. The ambient
dimension bounds the number of successful passes. The length of the
spanning list gives a directly available fuel bound.
-/

namespace GI.FiniteAlgebra

open Module

variable {F B : Type*} [Field F] [Ring B] [Algebra F B]

theorem Coordinates.dimension_le (a : Coordinates F B) : finrank F B ≤ a.gens.length := by
  have h := finrank_range_le_card (R := F) a.gens.get
  change finrank F (Submodule.span F (Set.range a.gens.get)) ≤ _ at h
  rwa [← rowSpan_range, a.spans, finrank_top, Fintype.card_fin] at h

namespace Cut

variable [DecidableEq F] [DecidableEq B] (a : Coordinates F B) {e f x y : B}

def firstCut (e f : B) : Option B :=
  (a.gens.map fun w => f*w*e).find? fun u => decide (u ≠ 0)

omit [DecidableEq F] in
theorem firstCut_some (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : firstCut a e f = some x) : x ≠ 0 ∧ f*x = x ∧ x*e = x := by
  unfold firstCut at h
  have hn := List.find?_some h
  simp only [decide_eq_true_eq] at hn
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  exact ⟨hn,by rw [← mul_assoc, ← mul_assoc, show f*f=f from hf],
    by rw [mul_assoc, show e*e=e from he]⟩

omit [DecidableEq F] in
theorem firstCut_none (h : firstCut a e f = none) : ∀ w, f*w*e = 0 := by
  unfold firstCut at h
  apply a.zero_of_gens (LinearMap.mulLeftRight F (f,e))
  intro w hw
  exact of_not_not (fun hn => List.find?_eq_none.mp h (f*w*e)
    (List.mem_map.mpr ⟨w,hw,rfl⟩) (decide_eq_true hn))

def inner (x : B) : B := (a.solve a (LinearMap.mulLeftRight F (x,x)) x).getD 0

omit [DecidableEq B] in
theorem inner_correct [IsSemisimpleRing B] (x : B) : x * inner a x * x = x :=
  a.solve_getD a (LinearMap.mulLeftRight F (x,x)) x (inner_inverse x)

def loop (e f : B) : ℕ → B → B → B × B
  | 0, x, y => (x,y)
  | k+1, x, y =>
    let i := rem e x y
    let j := rem f y x
    match firstCut a i j with
    | none => (x,y)
    | some u => loop e f k (x+u) (y+inversePiece i j u (inner a u))

variable [IsSemisimpleRing B] [Module.Finite F B]

theorem loop_correct (k : ℕ) (s : Pair e f x y)
    (hk : finrank F (fixed F (rem e x y)) ≤ k) :
    let z := loop a e f k x y
    Pair e f z.1 z.2 ∧ Terminal e f z.1 z.2 := by
  induction k generalizing x y with
  | zero =>
    have he : fixed F (rem e x y) = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hi : rem e x y ∈ fixed F (rem e x y) := (mem_fixed F _ _).mpr s.rem_idem
    rw [he, Submodule.mem_bot] at hi
    exact ⟨s,fun w => by change _ * _ * rem e x y = _; rw [hi, mul_zero]⟩
  | succ k ih =>
    rw [loop]
    dsimp only
    split
    next h => exact ⟨s,firstCut_none a h⟩
    next u h =>
      obtain ⟨hu,h₁,h₂⟩ := firstCut_some a s.rem_idem s.flip.rem_idem h
      have t := Pair.of_inner s.rem_idem s.flip.rem_idem h₁ h₂ (inner_correct a u)
      exact ih (s.add t) (Nat.le_of_lt_succ (lt_of_lt_of_le (s.rank_drop F t hu) hk))

def finish (e f : B) : B × B := loop a e f a.gens.length 0 0

theorem finish_correct (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    let z := finish a e f
    Pair e f z.1 z.2 ∧ Terminal e f z.1 z.2 :=
  loop_correct a _ (Pair.zero he hf) ((Submodule.finrank_le _).trans a.dimension_le)

def decideConjugacy (e f : B) : Option B :=
  let z := finish a e f
  if rem e z.1 z.2 = 0 ∧ rem f z.2 z.1 = 0 then some (z.1+z.2) else none

theorem decideConjugacy_some (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hs : e+f=1)
    (h : decideConjugacy a e f = some x) : IsUnit x ∧ x*e=f*x ∧ x*x=1 := by
  have s := (finish_correct a he hf).1
  unfold decideConjugacy at h
  dsimp only at h
  split at h
  next hh =>
    obtain rfl := Option.some.inj h
    exact s.completion hs hh.1 hh.2
  next => contradiction

theorem decideConjugacy_iff [Finite B] (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hs : e+f=1) : (decideConjugacy a e f).isSome ↔ Conjugate e f := by
  obtain ⟨s,h⟩ := finish_correct a he hf
  rw [s.decision hs h]
  simp only [decideConjugacy]
  split
  next hh => exact iff_of_true rfl hh
  next hh => exact iff_of_false (by simp) hh

end Cut
end GI.FiniteAlgebra
