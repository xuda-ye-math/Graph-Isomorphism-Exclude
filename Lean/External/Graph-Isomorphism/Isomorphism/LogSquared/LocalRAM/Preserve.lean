module

public import Isomorphism.LogSquared.LocalRAM.Realization
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Pointwise

@[expose] public section

/-!
# Pointwise lifts through restoration and budget adjustments

When the mass vanishes no child is recorded. Otherwise the single
child has exactly the frame named in the restoration ticket.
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

variable (N : Net.{i} x main c w u l a b m)
    (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)

variable (z : x.OrdinaryAt l)

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.Tasks
variable {v : Internal x.d} {H : Frame v}

variable (extra : N.X.Job → Prop)
    {Y : Type} {ok : Y → Prop} {guard : Prop} {mass eqns work calls : ℕ}

def Keeps (D : Fragment (ordinaryCalls N h z) Y ok guard mass eqns work calls) : Prop :=
  ∀ r ∈ D.visits (x.supply P f e), anchor N h extra ((networkTree N h).B.next (.inl z) r)

variable {N h P f e z extra} {D : Fragment (ordinaryCalls N h z) Y ok guard mass eqns work calls}

theorem Keeps.price {i j : ℕ} (hw : work ≤ i) (hc : calls ≤ j)
    (a : Keeps N h P f e z extra D) : Keeps N h P f e z extra (D.price hw hc) := a

theorem Keeps.adapt {new : Prop} {i j : ℕ} (hg : new → guard) (hm : mass ≤ i) (hk : eqns ≤ j)
    (a : Keeps N h P f e z extra D) : Keeps N h P f e z extra (D.adapt hg hm hk) := a

theorem Keeps.finish {Z : Type} {done : Z → Prop} (g : Y → Z) (fee : ℕ)
    (hg : ∀ y, ok y → done (g y)) (a : Keeps N h P f e z extra D) :
    Keeps N h P f e z extra (D.finish g fee hg) := a

variable (N h P f e z extra)

theorem restore_keeps (t : Track.Child z H) (hp : FrameTable.Pointwise H) :
    Keeps N h P f e z extra (restoreAt N h z t) := by
  unfold restoreAt Track.restore
  apply Keeps.price
  unfold Zero.choose
  split
  · exact fun _ h => (List.not_mem_nil h).elim
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact hp

theorem upper_keeps {n : ℕ} (edge : z.frame.UpperEdge H n) (hn : n ≤ 4)
    (work calls : ℕ) (hp : FrameTable.Pointwise H) :
    Keeps N h P f e z extra
      (Track.pendingUpper (ordinaryCalls N h z) main x.hd N.reserve (N.fee z) a work calls edge hn) := by
  unfold Track.pendingUpper
  apply Keeps.price
  exact restore_keeps N h P f e z extra (Track.upper_child edge hn) hp

end Job

end GI.LogSquared.Wide.Wire
end
