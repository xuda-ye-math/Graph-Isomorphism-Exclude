module

public import Isomorphism.LogSquared.WideRAM.Fork

@[expose] public section

/-!
# One physical exchange on a successful exit

The reply bound used to truncate arbitrary adversarial answers has no
effect on a good reply. The output must nevertheless use the prescribed
pullback and the final list compression in the original action.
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

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}

variable (hc : c.prices.bits = Origin.bits w p)

def ticket (x : Job) (a : x.Motion c w p) : x.Ask c w :=
  (a.ready hc).single x.j.left x.j.right

def recover (x : Job) (a : x.Motion c w p) (z : (x.ticket hc a).val.Reply) :=
  (a.ready hc).recover x.j.numbered x.j.cover.relations x.j.left x.j.right z

theorem returned (x : Job) (a : x.Motion c w p) (r : ℕ)
    (hf : ∀ d h (u : Faithful.Input d), u.Good (f d h u)) :
    (a.query hc r).run (x.responses P f e) =
      x.recover hc a (x.responses P f e (x.ticket hc a)) := by
  let z := x.ticket hc a
  change x.recover hc a (Room.limitReply z.val (x.responses P f e z)) = _
  exact congrArg (x.recover hc a) (Room.limitReply_eq z.val _ ((x.site z).good P f e hf))

theorem one_call (a : ∀ i, (y i).Motion c w p) (r : ℕ) (hy : Reads Γ y)
    (hf : ∀ d h (u : Faithful.Input d), u.Good (f d h u))
    (ask : Word Γ (fun i => ((y i).ticket hc (a i)).val.encode))
    (last : ∀ {β : Type} (g : β → α),
      Word (Γ.reindex g) (fun i =>
        ((y (g i)).pair P f e ((y (g i)).ticket hc (a (g i)))).2) →
      Word (Γ.reindex g) (fun i =>
        (y (g i)).j.encodeReply ((y (g i)).recover hc (a (g i))
          ((y (g i)).responses P f e ((y (g i)).ticket hc (a (g i))))))) :
    Replay Γ y P f e (fun i => (a i).query hc r) := by
  let z := fun i => (y i).ticket hc (a i)
  have q : Word Γ (fun i => ((y i).pair P f e (z i)).1) :=
    ((Num.const Γ 16).add hy.packet.length).put.append ask
  have play := Plays.ask q (fun i => ((y i).pair P f e (z i)).2)
  apply (play.finish (v := fun i => (y i).j.encodeReply ((y i).recover hc (a i)
    ((y i).responses P f e (z i)))) last).congr
  · exact fun _ => rfl
  exact fun i => congrArg (y i).j.encodeReply ((y i).returned hc (a i) r hf).symm

end Job

end GI.LogSquared.Wide.Wire
end
