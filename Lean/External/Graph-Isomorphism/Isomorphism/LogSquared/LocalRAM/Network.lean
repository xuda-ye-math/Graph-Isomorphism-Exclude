module

public import Isomorphism.LogSquared.LocalRAM.Capacity
public import Isomorphism.LogSquared.LocalRAM.Query

@[expose] public section

/-!
# Physical mixed addresses for an actual network

The top input has the ordinary tag. An external response is valid
for every limited packet, so all executed jobs return good values.
Only their occurrence in the actual traversal matters to replay.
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


open GI.Quartic.OrdinaryRAM (visiblePacket initialVisible AuxWire Reach)
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame
universe i

variable {u l a b m : ℕ} {x : Job} {main : GI.CFSG}
abbrev Net (x : Job) (main : GI.CFSG) (c : Rules) (w u l a b m : ℕ) :=
  Track.Network.{i} x.F main x.hd c w u l a b m

variable (N : Net.{i} x main c w u l a b m)
    (h : Stair.Hard x.F x.hd c)

def networkTree (N : Net.{i} x main c w u l a b m)
    (h : Stair.Hard x.F x.hd c) : x.TaskTree c w u :=
  N.tree x.exact (x.F.mass_positive.mpr h.residual.1)

variable (E : AuxWire N.X)

def encoding : Format (networkTree N h) where
  read
    | .inl z => message z
    | .inr z => true :: E.input z
  write
    | .inl z => z.job.encodeReply
    | .inr z => E.output z
  output _ := rfl

theorem start_message : (encoding N h E).read (networkTree N h).root =
    initialVisible x.F := rfl

theorem supply_good (hf : ∀ d h (u : Faithful.Input d), u.Good (f d h u))
    (z : Restricted x c w u) : Wide.valid z (x.supply P f e z) :=
  (x.site z.val).good P f e hf

theorem network_good (P : Projections c w) (e : ℕ)
    (hf : ∀ d h (u : Faithful.Input d), u.Good (f d h u))
    (z : (networkTree N h).B.Node) :
    (networkTree N h).B.Good z
      (((networkTree N h).program.execute z).run (x.supply P f e)) :=
  (networkTree N h).program.correct z _ (N.correct _ _) (fun q _ => supply_good hf q)

end Job

end GI.LogSquared.Wide.Wire
end
