module

public import Isomorphism.LogSquared.WideRAM.Trace

@[expose] public section

/-!
# From the whole-frame traversal to the compact service program

The only remaining ordinary traversal obligation here is the formula
for the next short request or the final answer. All projection and
faithful calls are executed by the two given programs.
-/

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

namespace WholeJob

variable (A : Family c w) (P : Projections c w) (f : Responses) (e : ℕ) (x : WholeJob)

def Visible : Prop := Deck.Available (fun y => ∃ x : WholeJob, x.deck A P f e = y)

def initial := header x.d x.j.payload.encode

def final := x.j.encodeReply (x.result A P f e)

theorem implement
    (p : Projector P (k+1+1)) (q : FaithfulPort f (k+1+1))
    (h : Visible A P f e) : Implements k N WholeJob.d initial (final A P f e) := by
  obtain ⟨R,a,b,run⟩ := Site.resolve p q e
  let X := deck A P f e
  have bound : Paid N WholeJob.d (fun y => y.maximum c) :=
    ⟨(Exact.box c).param,(Exact.box c).size,fun _ => le_rfl⟩
  have size := ((Paid.const _ _ 2).mul bound).add (Paid.const _ _ 1)
  have price := (Paid.input N WholeJob.d).change_size a b
  have calls : ∀ y : WholeJob, (X y).children R k (LogSquaredBudget a b y.N y.d) := by
    intro y z hz
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    intro s hs clean
    exact (run (y.site r) s hs clean).mono
      (LogSquaredBudget.mono (Nat.le_add_left y.j.measure y.d) le_rfl)
  have tape := tape_bound (X := X) (number A P f e) size price
    (fun y => questions A P f e y) calls
  exact install (X := X) (ok := fun y => ∃ z, X z = y) h
    (fun y => ⟨y,rfl⟩) (input A P f e) tape price calls

end WholeJob

end GI.LogSquared.Wide.Wire
end
