module

public import Isomorphism.LogSquared.LocalRAM.RowCast

@[expose] public section

/-!
# Preservation by the row continuations

The early comparison uses only physical requests before restoration.
In the late stage the expanded comparison may already have made
recursive calls. The remaining tickets always have pointwise lifts.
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

open GI.Faithful.Linked.Presented

theorem first_keeps (p : (asInput z).Pair) :
    Keeps N h P f e z extra (firstPiece N h z p) := by
  unfold Keeps firstPiece Track.Pending.early
  erw [(Local.first_fields (B := (networkTree N h).B) (P := (networkTree N h).program) (x := .inl z)
    main _ _ _).2,Comparison.visits]
  intro r hr
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hr
  exact restore_keeps N h P f e z extra (Track.row_child main N.enough _ _ q)
    (Side.Ticket.pointwise q) r hq

variable (entry : z.frame.Entry H) (s : H.Stage true)
    (p : GeneratorCoset (v.cover.group × v.cover.group)) (J : s.Joined p)
    (A : Track.Expanded (ordinaryCalls N h z) s p J work calls)

theorem recover_keeps (hl : 0 < l) (ha : Keeps N h P f e z extra A) :
    Keeps N h P f e z extra (Track.recover (ordinaryCalls N h z) main N.reserve
      x.hd hl entry (N.fee z) a s p J A) := by
  unfold Keeps Track.recover
  dsimp only [Fragment.chain,Fragment.chainVisits]
  intro r hr
  rcases List.mem_append.mp hr with left|right
  · exact ha r left
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp right
  exact restore_keeps N h P f e z extra (Track.joined_child main hl entry s p J q)
    (Side.Join.Ticket.pointwise q) r hq

end Job

end GI.LogSquared.Wide.Wire
end
