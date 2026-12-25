module

public import Isomorphism.LogSquared.LocalRAM.ShortTrace
public import Isomorphism.LogSquared.LocalRAM.LatePath

@[expose] public section

/-!
# Actual restoration calls for a row of a reached ordinary frame

An expanded comparison can itself be recursive. Retain its script
before appending the optional calls and keep the root measure on
every child, including the children of a duplicate frame.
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

variable (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))

include hf

theorem early_trace (p : (asInput z).Pair)
    (init : Option (Bilateral.Initial p ((asInput z).stage false)) → Script → Prop)
    (hi : init (((pending N h z).first p).body.run (x.supply P f e))
      (events ((pending N h z).first p).body (x.supply P f e)
        (Local.outside (encoding N h E).wire (x.supply P f e)))) :
    Covered N h E P f e z (firstPiece N h z p)
      ((Bilateral.early x.hd x.j.measure p ((asInput z).stage false)).Accepts init) := by
  choose scripts log agrees using fun q : Wide.Rows.Ticket ((asInput z).stage false) p =>
    restore_script N h E P f e z (Track.row_child main N.enough _ _ q) hf
  exact Local.short_trace (B := (networkTree N h).B) (x := .inl z)
    (P := (networkTree N h).program) (W := (encoding N h E).wire) (f := x.supply P f e)
    main ((pending N h z).first p) (fun q => restoreAt N h z (Track.row_child main N.enough _ _ q))
    (N.fee z) x.hd x.j.measure init hi (scripts := scripts) (fun q => ⟨log q,agrees q⟩)

variable {work calls : ℕ} (entry : z.frame.Entry H) (s : H.Stage true)
    (p : GeneratorCoset (v.cover.group × v.cover.group)) (J : s.Joined p)
    (A : Track.Expanded (ordinaryCalls N h z) s p J work calls)

theorem expanded_trace (hl : 0 < l)
    (init : Option (Bilateral.Expanded p s) → Script → Prop)
    (hi : Covered N h E P f e z A init) :
    Covered N h E P f e z (Track.recover (ordinaryCalls N h z) main N.reserve x.hd hl
      entry (N.fee z) a s p J A)
      ((Bilateral.late x.hd x.j.measure p s J).Accepts init) := by
  obtain ⟨start,log,ok⟩ := hi
  choose scripts reports matched using fun q : J.Ticket =>
    restore_script N h E P f e z (Track.joined_child main hl entry s p J q) hf
  let L := Track.ticket (ordinaryCalls N h z) main N.reserve x.hd hl entry a s p J
  let r := fun q => (restoreAt N h z (Track.joined_child main hl entry s p J q)).body.run
    (x.supply P f e)
  have heq : (fun q => (L q).body.run (x.supply P f e)) = r := by
    dsimp only [L,Track.ticket,Fragment.adapt,r,restoreAt]
  refine ⟨start ++ (A.chainLog (J.answer (N.fee z)) L (x.supply P f e)).flatMap scripts,?_,
    _,_,ok,r,scripts,(fun q _ => matched q),?_,?_⟩
  · unfold Track.recover
    apply Local.Reports.chain _ _ _ _ _ log
    intro q _
    apply Local.Reports.adapt
    exact reports q
  · dsimp only [Track.recover,Fragment.chain]
    erw [A.continueWith_run (J.answer (N.fee z)) L,heq]
    exact Bilateral.result_late x.hd x.j.measure p s J _ _ r
  · erw [Fragment.chainLog,heq,Bilateral.path_late x.hd x.j.measure p s J _ _ r]

end Job

end GI.LogSquared.Wide.Wire
end
