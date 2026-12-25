module

public import GITheory.LogSquared.Classical.FourthTarget
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Tensor

@[expose] public section

/-!
# Choosing sections of the refined line projections
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

variable {s : List V} {f g : Dual E V}

theorem detects (hs : Spans E s) (hf : f ≠ 0) : ∃ v ∈ s, f v ≠ 0 := by
  by_contra! h
  exact hf (LinearMap.ext_on hs (fun x hx => h x hx))

variable [DecidableEq E]

def pivot (s : List V) (f : Dual E V) : V :=
  match s.find? (fun x => decide (f x ≠ 0)) with
  | some x => (f x)⁻¹ • x
  | none => 0

theorem pivot_value (hs : Spans E s) (hf : f ≠ 0) : f (pivot s f) = 1 := by
  rw [pivot]
  cases he : s.find? (fun x => decide (f x ≠ 0)) with
  | none =>
    obtain ⟨x,hx,h⟩ := detects hs hf
    exact False.elim (List.find?_eq_none.mp he x hx (decide_eq_true h))
  | some x =>
    have hn : f x ≠ 0 := of_decide_eq_true (List.find?_some
      (p := fun v => decide (f v ≠ 0)) he)
    exact (map_smul f _ x).trans (inv_mul_cancel₀ hn)

theorem section_eq (hs : Spans E s) (hf : f ≠ 0) (c : E) : f (c • pivot s f) = c := by
  rw [map_smul,pivot_value hs hf,smul_eq_mul,mul_one]

omit [DecidableEq E] in
theorem compare (v : V) (hv : f v = 1) (h : ∀ x, f x = 0 → g x = 0) :
    g = g v • f := by
  apply LinearMap.ext
  intro x
  have he := h (x - f x • v) (by rw [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  rw [LinearMap.smul_apply,smul_eq_mul,he,mul_comm]

theorem same_line (hs : Spans E s) (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ∀ x, f x = 0 → g x = 0) : E ∙ f = E ∙ g := by
  have he := compare _ (pivot_value hs hf) h
  have hn : g (pivot s f) ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact hg he
  exact span_singleton_eq_span_singleton.mpr ⟨Units.mk0 _ hn,he.symm⟩

end GI.LogSquared.Coordinates

