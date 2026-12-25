module

public import Isomorphism.LogSquared.CarrierRAM.Network

@[expose] public section

/-! # A single numerical workspace envelope including all tag bits -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula


def space (n : ℕ) := reads n + writes n + 6

theorem space_poly : Poly space :=
  ((input_poly vectorPower chartPower).add (output_poly vectorPower chartPower)).add
    (GI.RAM.Formula.Poly.const 6)

variable {hd : 5 ≤ d}

theorem bounds (z : (jobs R e hd).Job) (r : (jobs R e hd).Reply z)
    {n K : ℕ} (hn : space n ≤ K) (h : Within n (atJob z) r) :
    ((envelope R e hd).input z).length + 1 ≤ K ∧ ((envelope R e hd).output z r).length ≤ K := by
  rw [output_eq]
  have hi := (input_bound z).trans (Nat.add_le_add_right h.1 _)
  exact ⟨(Nat.succ_le_succ hi).trans ((Nat.add_le_add_right
    (Nat.le_add_right _ (writes n)) 6).trans hn),
    h.2.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hn))⟩

end GI.LogSquared.Wide.VectorEntry.Carrier
end
