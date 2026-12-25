module

public import Isomorphism.LogSquared.WideRAM.Separation
public import Isomorphism.LogSquared.WideRAM.Allowance
public import Isomorphism.LogSquared.WideRAM.Negative

@[expose] public section

/-!
# Boolean choice of the orbit exit and of the residual branch
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

variable {j : ∀ i, Internal (d i)}

def accepts {n : ℕ} (x : Internal n) (c : Rules) (h : 5 ≤ n) : Prop :=
  Origin.count x + 1 ≤ Origin.allowance (whole x) c h ∧ Origin.separates x (whole x)

theorem accepts_num (c : Rules) (h : ∀ i, 5 ≤ d i) (hd : Num Γ d)
    (hw : Word Γ (fun i => (j i).payload.encode)) :
    Num Γ (fun i => bit (accepts (j i) c (h i))) := by
  obtain ⟨hn,hs,hr⟩ := cover_data (j := j) hw
  have hm := (orbit_data (j := j) hn hr).1
  have ha := allowance_num (j := j) c h hd hw
  refine bit_and ?_ (separates_num (j := j) (fun i => whole (j i)) hn hs hr)
  apply (hm.iteLt ha (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  by_cases ht : Origin.count (j i) < Origin.allowance (whole (j i)) c (h i)
  · exact (ite_eq_left ht).trans (bit_true ht).symm
  · exact (ite_eq_right ht).trans (bit_false ht).symm

theorem residual_num (c : Rules) (h : ∀ i, 5 ≤ d i) (hd : Num Γ d)
    (hw : Word Γ (fun i => (j i).payload.encode)) :
    Num Γ (fun i => bit (Origin.Residual (whole (j i)) c (h i))) :=
  (bit_and (bit_not (whole_num (j := j) hw))
    (bit_not (accepts_num (j := j) c h hd hw))).congr fun i =>
      congrArg bit (propext (gate_failed (whole (j i)) c (h i)).symm)

end GI.LogSquared.Wide.Wire
end
