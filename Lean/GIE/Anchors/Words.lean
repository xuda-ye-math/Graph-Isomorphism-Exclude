module

public import GIE.Restriction.Graphs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Padded tuples and individual colours

Index zero is a blank. Repetitions are harmless, since the initial
equivalence relation only depends on the set of vertices named. -/

noncomputable section
namespace GIE.Anchors

open GI Equiv GIE.Closure GIE.Lift

abbrev span (n k : ℕ) := (n+1)^k
abbrev Code (n k : ℕ) := Fin (span n k)
variable {n k t : ℕ}

def digit (a : Code n k) : Fin k → Fin (n+1) := finFunctionFinEquiv.symm a

def support (a : Code n k) (x : Fin n) := ∃ i, digit a i = x.succ

def ink (a : Code n k) (x : Fin n) : Bits :=
  List.ofFn fun j => decide (digit a j = x.succ)

theorem ink_eq {a : Code n k} {x y : Fin n} :
    ink a x = ink a y ↔ x = y ∨ ¬support a x ∧ ¬support a y := by
  constructor
  · intro h
    have e (i) : digit a i = x.succ ↔ digit a i = y.succ := by
      simpa [decide_eq_decide] using congrFun (List.ofFn_injective h) i
    apply or_iff_not_imp_left.mpr
    intro ne
    constructor
    · rintro ⟨i,hi⟩
      exact ne (Fin.succ_injective _ (hi.symm.trans ((e i).mp hi)))
    · rintro ⟨i,hi⟩
      exact ne (Fin.succ_injective _ (((e i).mpr hi).symm.trans hi))
  · rintro (rfl|⟨hx,hy⟩)
    · rfl
    apply congrArg List.ofFn
    funext i
    simp [show digit a i ≠ x.succ from fun e => hx ⟨i,e⟩,
      show digit a i ≠ y.succ from fun e => hy ⟨i,e⟩]

def name (a : Fin k → Fin n) : Code n k := finFunctionFinEquiv (fun i => (a i).succ)

theorem support_name (a : Fin k → Fin n) :
    support (name a) = (fun x => x ∈ Set.range a) := by
  funext x
  simp [support,digit,name,Set.mem_range]

def move (p : Maps n) (a : Code n k) : Code n k :=
  finFunctionFinEquiv fun i =>
    (finSuccEquiv n).symm (((finSuccEquiv n) (digit a i)).map p)

theorem moved (p : Maps n) (a : Code n k) (x : Fin n) (i : Fin k) :
    digit (move p a) i = (p x).succ ↔ digit a i = x.succ := by
  have h : ∀ z : Fin (n+1), ((finSuccEquiv n) z).map p = some (p x) ↔ z = x.succ := by
    intro z
    refine Fin.cases ?_ (fun j => ?_) z
    · simp [Ne.symm (Fin.succ_ne_zero x)]
    · simp [p.injective.eq_iff]
  unfold move digit
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_eq,finSuccEquiv_succ]
  exact h _

theorem ink_move (p : Maps n) (a : Code n k) (x : Fin n) :
    ink a x = ink (move p a) (p x) := by
  apply congrArg List.ofFn
  funext i
  simp [moved]

/-- A tuple of at most k distinct vertices is interchangeable with a
padded code. The graph algorithm can try every code without deciding
whether it is a shortest or injective presentation. -/
def Spans (G : SimpleGraph (Fin n)) (t k : ℕ) : Prop :=
  ∃ a : Code n k, ∀ x, ordinary G t (support a) x

def Roots (G : SimpleGraph (Fin n)) (t k : ℕ) : Prop :=
  ∃ a : Fin k ↪ Fin n, ∀ x, ordinary G t (fun y => y ∈ Set.range a) x

theorem Roots.spans {G : SimpleGraph (Fin n)} (h : Roots G t k) : Spans G t k := by
  obtain ⟨a,ha⟩ := h
  exact ⟨name a,by rw [support_name]; exact ha⟩

end GIE.Anchors
