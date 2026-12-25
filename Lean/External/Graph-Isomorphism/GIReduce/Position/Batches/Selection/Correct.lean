module

public import GIReduce.Position.Batches.Selection.Orbit
public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# A simultaneous correction by point stabilizers

The new coordinate is solved by one orbit search under the subgroup of
J fixing the already corrected points. The search uses the original
faithful domain together with the small conjugate-label domain. No orbit
of a tuple of labels is enumerated.
-/

namespace GI.Position.Batches.Selection.Flag

variable {H P : Type*} [Group H] {J : Subgroup H} [J.Normal]
  [Fintype P] [DecidableEq P] (D : Flag J)
  [Fintype (Orbit D.V)] [DecidableEq (Orbit D.V)]
  (ρ : RightAction H P) (ps : List P) (js : List H)
  (hρ : Function.Injective ρ.toPerm) (hp : ∀ p, p ∈ ps) (hj : listGroup js = J)

def fixer (prev : List H) : List H :=
  ρ.kernelList (move D.V) ps (prev.map (atConjugate D.V)) js

include hρ hp hj in
theorem fixer_spec (prev : List H) (k : H) :
    k ∈ listGroup (D.fixer ρ ps js prev) ↔ k ∈ J ∧ D.fixes prev k := by
  rw [fixer,RightAction.kernelList,Sift.fastPointwise_correct _ _ _
    (ρ.sum_base_of_faithful _ _ _ hp hρ _),hj,List.forall_mem_map,List.forall_mem_map]
  simp only [RightAction.sum_inr,Sum.inr.injEq,at_mul,at_eq]
  rfl

include hρ hp in
theorem fixer_length (prev : List H) :
    (D.fixer ρ ps js prev).length ≤ js.length +
      (prev.length + ps.length) * (Fintype.card P + Fintype.card (Orbit D.V)) := by
  exact (ρ.kernelList_length _ _ _ _ (ρ.sum_base_of_faithful _ _ _ hp hρ _)).trans
    (by rw [List.length_map])

def candidates (prev : List H) (a : H) :=
  Sift.orbitReps (move D.V) (atConjugate D.V a) (D.fixer ρ ps js prev)

theorem candidates_length (prev : List H) (a : H) :
    (D.candidates ρ ps js prev a).length ≤ Fintype.card (Orbit D.V) :=
  Sift.orbitReps_length _ _ _

variable (as : List H) (r : D.Roster as)

def accepts (a g k : H) :=
  as.any fun b => decide (atConjugate D.V (a*(k*g)) = atConjugate D.V b)

omit [Fintype (Orbit D.V)] in
theorem accepts_iff (a g k : H) : D.accepts as a g k ↔ D.hits as a (k*g) := by
  simp only [accepts,List.any_eq_true,decide_eq_true_eq,at_eq]
  rfl

def first (prev : List H) (a g : H) :=
  ((D.candidates ρ ps js prev a).find? (D.accepts as a g)).getD 1

include hρ hp hj r

theorem first_spec (prev : List H) (a g : H) (ha : D.kernel a ∉ prev.map D.kernel) :
    let k := D.first ρ ps js as prev a g
    k ∈ J ∧ D.fixes prev k ∧ D.hits as a (k*g) := by
  have : Finite H := Finite.of_injective _ hρ
  unfold first
  cases he : (D.candidates ρ ps js prev a).find? (D.accepts as a g) with
  | none =>
    obtain ⟨j,hfix,b,hb,heq⟩ := D.correct_one r a g prev ha
    have hj' := (D.fixer_spec ρ ps js hρ hp hj prev j.val).mpr ⟨j.property,hfix⟩
    obtain ⟨k,hk,hm⟩ := Sift.orbitReps_complete (move D.V) (atConjugate D.V a) _ hj'
    exfalso
    apply List.find?_eq_none.mp he k hk
    apply (D.accepts_iff _ _ _ _).mpr
    rw [at_mul,at_mul,at_eq] at hm
    change D.label (a*k) = D.label (a*j.val) at hm
    exact ⟨b,hb,by rw [← mul_assoc,D.label_mul,hm,← D.label_mul,mul_assoc,heq]⟩
  | some k =>
    have hk := Sift.orbitReps_inside (move D.V) (atConjugate D.V a)
      (D.fixer ρ ps js prev) k (List.mem_of_find?_eq_some he)
    exact ⟨((D.fixer_spec ρ ps js hρ hp hj prev k).mp hk).1,
      ((D.fixer_spec ρ ps js hρ hp hj prev k).mp hk).2,
      (D.accepts_iff as a g k).mp (List.find?_some he)⟩

def adjust (g : H) : List H → H
  | [] => g
  | a :: prev =>
    let u := adjust g prev
    D.first ρ ps js as prev a u * u

theorem adjust_spec (g : H) (xs : List H) (hn : (xs.map D.kernel).Nodup) :
    let u := D.adjust ρ ps js as g xs
    u*g⁻¹ ∈ J ∧ ∀ x ∈ xs, D.hits as x u := by
  induction xs with
  | nil => simp [adjust]
  | cons a prev ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    obtain ⟨hu,hs⟩ := ih hn.2
    obtain ⟨hk,hf,ha⟩ := D.first_spec ρ ps js hρ hp hj as r prev a
      (D.adjust ρ ps js as g prev) hn.1
    rw [adjust]
    refine ⟨by rw [mul_assoc]; exact J.mul_mem hk hu,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ha
    obtain ⟨b,hb,he⟩ := hs x hx
    exact ⟨b,hb,by rw [← mul_assoc,D.label_mul,hf x hx,← D.label_mul,he]⟩

end GI.Position.Batches.Selection.Flag
