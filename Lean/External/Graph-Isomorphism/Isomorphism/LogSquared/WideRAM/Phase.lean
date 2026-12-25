module

public import Isomorphism.LogSquared.WideRAM.Ask
public import Isomorphism.First.Alternative.Short.Second.Visible
public import Isomorphism.LogSquared.Feedback.Tape

@[expose] public section

/-!
# The two ports of a wide second-pass question

A false tag asks for the top projection at the local numerical bound.
A true tag is reserved for the resulting faithful request. The outer
parameter precedes either tag when the controller invokes its child.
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

structure Phase where
  d : ℕ
  D : ℕ
  m : ℕ
  r : Short D
  h : Admissible r d
  z : r.topQuestion.Reply
  good : r.topQuestion.Good z
  f : ∀ x : AtDegree d r.squareDegree, Reply x

namespace Phase

variable (x : Phase)

def N := max x.m x.r.measure

def question := ShortRead.Second.question x.m x.r
def project := false :: ShortRead.Second.project x.N x.r.topQuestion
def dispatch := ask x.r x.h x.z x.good
def extra := (x.dispatch.requests x.f).map (exchange x.f)
def log := (x.project,x.r.topReply x.z) :: x.extra
def result := x.r.wireReply (x.dispatch.run x.f)

def deck : Deck := ⟨x.d,x.question,x.log,x.result⟩

theorem play {y : α → Phase} (hw : Word Γ (fun i => (y i).question)) :
    Plays Γ (fun i => (y i).log) (fun i => (y i).result) := by
  have req := (Word.bit Γ false).append
    (ShortRead.Second.project_word (r := fun i => (y i).r) (m := fun i => (y i).m) hw)
  have packet := (ShortRead.Second.read_question (r := fun i => (y i).r)
    (m := fun i => (y i).m) hw).2
  have start := Plays.ask req (fun i => (y i).r.topReply (y i).z)
  apply start.bind (r := fun i => (y i).extra) (v := fun i => (y i).result)
  intro β e top
  exact projected (fun i => (y (e i)).h) (fun i => (y (e i)).f)
    (fun i => (y (e i)).z) (fun i => (y (e i)).good) (packet.reindex e) top

end Phase

end GI.LogSquared.Wide.Wire
end
