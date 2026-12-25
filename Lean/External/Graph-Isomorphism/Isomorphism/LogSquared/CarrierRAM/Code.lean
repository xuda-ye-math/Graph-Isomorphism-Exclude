module

public import Isomorphism.LogSquared.CarrierRAM.Dispatch
public import Isomorphism.LogSquared.LocalRAM.Tag

@[expose] public section

/-! # Dispatch a single replay program by the family and packet tags -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula


open GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers

abbrev Code := Jobs.Kind → Stack.Rule
namespace Code
def tagged (c : Code) : Stack.Rule :=
  Stack.dispatch (c .vector) (Stack.dispatch (c .chart) (c .attachment))

def total (c : Code) : Stack.Rule :=
  Stack.dispatch (tagged c) (Stack.dispatch (tagged c)
    (Stack.dispatch (tagged c) (tagged c)))

theorem selects (c : Code) (k : Jobs.Kind) (x : Bits) (l : Script) (r : Bits) :
    tagged c (Jobs.tag k x) l r ↔ c k x l r := by cases k <;> rfl

theorem at_mark (c : Code) (x : Bits) (l : Script) (r : Bits) :
    total c (false :: x) l r ↔ tagged c x l r := Iff.rfl

theorem at_principal (c : Code) (x : Bits) (l : Script) (r : Bits) :
    total c (true :: false :: x) l r ↔ tagged c x l r := Iff.rfl

theorem at_extra (c : Code) (b : Bool) (x : Bits) (l : Script) (r : Bits) :
    total c (true :: true :: b :: x) l r ↔ tagged c x l r := by cases b <;> rfl

variable {hd : 5 ≤ d}
theorem dispatches (c : Code) (z : (jobs R e hd).Job) (l : Script) (r : Bits) :
    total c ((envelope R e hd).input z) l r ↔ c (atJob z).kind (atJob z).word l r := by
  refine Iff.trans ?_ (selects c (atJob z).kind (atJob z).word l r)
  rcases z with v | v | v | v
  · exact at_mark c _ l r
  · exact at_principal c _ l r
  · exact at_extra c false _ l r
  · exact at_extra c true _ l r

def Uniform {α : Type} (Γ : Context α) (c : α → Code) :=
  ∀ k : Jobs.Kind, Stack.Uniform Γ (fun t => c t k)

theorem uniform_total {α : Type} {Γ : Context α} {c : α → Code} (hc : Uniform Γ c) :
    Stack.Uniform Γ (fun t => total (c t)) := by
  have h : Stack.Uniform Γ (fun t => tagged (c t)) := by
    unfold tagged
    apply Stack.Uniform.dispatch
    · exact hc .vector
    apply Stack.Uniform.dispatch
    · exact hc .chart
    exact hc .attachment
  unfold total
  apply Stack.Uniform.dispatch h
  apply Stack.Uniform.dispatch h
  apply Stack.Uniform.dispatch <;> exact h

end Code

end GI.LogSquared.Wide.VectorEntry.Carrier
end
