module

public import Isomorphism.LogSquared.WideRAM.Rates

@[expose] public section

/-!
# A single implementation of the local step in the second round

The request is the original short word prefixed by the parent measure
and degree. The output agrees with the induced answer used by the
abstract traversal, including its choice of generators.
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

namespace Site
variable {P : Projections c w} {f : Responses}

def request (x : Site c w) := header x.d (ShortRead.Second.question x.j.measure x.z.val)

def reply (P : Projections c w) (f : Responses) (e : ℕ) (x : Site c w) :=
  x.z.val.wireReply (x.answer P f e)

theorem resolve (p : Projector P (k+1)) (q : FaithfulPort f (k+1)) (e : ℕ) :
    Implements k (size (c := c) (w := w)) Site.d request (reply P f e) := by
  let Y := phase P f
  have h := bound P f
  have r := Phase.compile (Y := Y) h (h.change_size (p.a*(w+1+2)^2) p.b)
    ((h.pow 3).change_size q.a q.b) (fun x => project p x f) (fun x => child q x P)
  obtain ⟨code,a,b,run⟩ := r
  refine ⟨code,a,b,fun x => ?_⟩
  unfold reply
  rw [← x.same P f e]
  exact run x

end Site

end GI.LogSquared.Wide.Wire
end
