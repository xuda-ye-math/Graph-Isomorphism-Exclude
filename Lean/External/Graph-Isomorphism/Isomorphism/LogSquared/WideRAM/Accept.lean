module

public import Isomorphism.LogSquared.WideRAM.Counts

@[expose] public section

/-! # Decide the orbit exit using the actual kernel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job


def accepts (x : Job) (c : Rules) : Prop :=
  Origin.count x.j + 1 ≤ Origin.allowance x.F c x.hd ∧ Origin.separates x.j x.F

variable {y : α → Job} (h : Reads Γ y)
include h

theorem Reads.allowance (c : Rules) :
    Num Γ (fun i => Origin.allowance (y i).F c (y i).hd) := by
  have hl := Cap.log_num ((Num.const Γ 16).add h.packet.length)
  have hb := Cap.fixed_power (h.degree.add (Num.const Γ 2)) c.base.param
  have hs := Cap.fixed_power (hl.add (Num.const Γ 1)) c.base.size
  exact (h.mean.add (Num.const Γ 1)).mul (hb.mul hs)

theorem Reads.accept (c : Rules) : Num Γ (fun i => bit ((y i).accepts c)) := by
  obtain ⟨hn,_,hr⟩ := cover_data (j := fun i => (y i).j) h.packet
  have hm := (orbit_data (j := fun i => (y i).j) hn hr).1
  have ha := h.allowance c
  refine bit_and ?_ (separates_num (j := fun i => (y i).j) (fun i => (y i).F) hn h.gen hr)
  apply (hm.iteLt ha (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  by_cases ht : Origin.count (y i).j < Origin.allowance (y i).F c (y i).hd
  · exact (ite_eq_left ht).trans (bit_true ht).symm
  · exact (ite_eq_right ht).trans (bit_false ht).symm


end Job

end GI.LogSquared.Wide.Wire
end
