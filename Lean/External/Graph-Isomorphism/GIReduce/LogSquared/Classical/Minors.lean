module

public import GITheory.LogSquared.Classical.Covectors
public import GIReduce.LogSquared.Classical.Requests

@[expose] public section

/-!
# Testing a line of covectors using only scalar comparisons

One minor request evaluates two images of the fixed covector on two
members of a primal spanning list and compares two scalar products.
The remaining requests are multiplication and inversion in the acting
group. No equality operation on maps, subspaces or vectors is supplied.
-/

namespace GI.LogSquared.Classical.Natural.Minors
open Module GI.FiniteAlgebra

inductive Op (J : Type) (V : Type*)
  | mul (g h : J)
  | inv (g : J)
  | test (g h : J) (a b : V)

variable {J : Type} {V K : Type*}

def Reply : Op J V → Type
  | .mul .. | .inv .. => J
  | .test .. => Bool

abbrev Plan (J : Type) (V : Type*) := Query (Reply (J := J) (V := V))

variable [Group J] [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    (Q : ProjectiveRight K J V) (x : Dual K V)

def minor (f g : Dual K V) (a b : V) : Bool := decide (f a * g b = g a * f b)

def service : ∀ q : Op J V, Reply q
  | .mul g h => g*h
  | .inv g => (g⁻¹ : J)
  | .test g h a b => minor ((dualAction Q).act g x) ((dualAction Q).act h x) a b

abbrev Checked {α : Type*} (z : Plan J V α) (y : α) (n : ℕ) : Prop :=
  Counted (service Q x) z y n

def every {α : Type*} (f : α → Plan J V Bool) : List α → Plan J V Bool
  | [] => .done true
  | a::l => (f a).bind fun b => (every f l).bind fun c => .done (b && c)

theorem every_spec {α : Type*} {f : α → Plan J V Bool} {g : α → Bool} {n : ℕ}
    (h : ∀ a, Checked Q x (f a) (g a) n) (l : List α) :
    Checked Q x (every f l) (l.all g) (l.length*n) := by
  induction l with
  | nil => exact Counted.ret _ _ _
  | cons a l ih =>
    rw [every,List.all_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (h a).bind ?_
    exact ih.map (fun b => g a && b)

def compare (v : List V) (g h : J) : Plan J V Bool :=
  every (fun a => every (fun b => .ask (.test g h a b) .done) v) v

theorem cross [DecidableEq (Dual K V)] {v : List V} (hv : Spans K v) (f g : Dual K V) :
    (v.all fun a => v.all (minor f g a)) = equalLine (v.map (Dual.eval K V)) f g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,minor,decide_eq_true_eq,equalLine,List.forall_mem_map,
    Dual.eval_apply]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  exact ⟨fun h => LinearMap.ext_on hv (fun b hb => h b hb),
    fun h b _ => DFunLike.congr_fun h b⟩

theorem compare_spec [DecidableEq (Dual K V)] {v : List V} (hv : Spans K v) (g h : J) :
    Checked Q x (compare v g h) (equalLine (v.map (Dual.eval K V))
      ((dualAction Q).act g x) ((dualAction Q).act h x)) (v.length^2) := by
  rw [← cross hv,sq]
  unfold compare
  apply every_spec
  intro a
  rw [← Nat.mul_one v.length]
  apply every_spec
  intro b
  exact ⟨rfl,le_rfl⟩

end GI.LogSquared.Classical.Natural.Minors

