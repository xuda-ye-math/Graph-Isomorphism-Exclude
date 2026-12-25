module

public import Isomorphism.LogSquared.LinearRAM.Head

@[expose] public section

/-! # A head table is specified by visible words and the installed port -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LinearPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.LogSquared.Wide.Principal (Schedule)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z

open GI.Quartic.OrdinaryRAM
open GI.LogSquared.Wide.Focused
open GI.Faithful.Linked

structure Head (p : Sweep.Port) where
  G : Type
  [group : Group G]
  degree : ℕ
  R : Numbered p.d degree G
  I : GI.Tables.Input G
  bound : I.measure R ≤ p.N
  margin : GI.LogSquared.Wide.Labels.Margin
    (Equations.head R (Early.letters p.F)).split p.F p.c p.w p.u p.N

attribute [instance] Head.group

namespace Head

variable {p : Sweep.Port} (t : Head p)

abbrev split := (Equations.head t.R (Early.letters p.F)).split
abbrev call := (p.tables t.split t.I t.bound t.margin).body

def generators := (Codec.permutation t.degree).list.put (t.R.gens.map t.R.action)
def question := (t.I.packet t.R).encode
def response := QuarticJoined.reply t.R (p.output t.call)

end Head

def Exchange (p : Sweep.Port) (n : ℕ) (gens request : Bits) (s : Script) (answer : Bits) :=
  ∃ t : Head p, n = t.degree ∧ gens = t.generators ∧ request = t.question ∧
    s = p.log t.call ∧ answer = t.response

theorem play {p : α → Sweep.Port} (tables : Sweep.TablesPlay Γ p)
    {n : α → ℕ} {gens request answer : α → Bits} {s : α → Script}
    (seen : ∀ i, Exchange (p i) (n i) (gens i) (request i) (s i) (answer i))
    (hn : Num Γ n) (hg : Word Γ gens) (hw : Word Γ request) : Plays Γ s answer := by
  choose t degree lists input script output using seen
  have h := headGiven (fun i => (t i).R) (fun i => Early.letters (p i).F)
    (hn.congr degree) (hg.congr lists)
  exact (tables id ⟨id,fun _ _ => rfl⟩ (fun i => (t i).R) (fun i => (t i).split)
    (fun i => (t i).I) (fun i => (t i).bound) (fun i => (t i).margin)
    h (hw.congr input)).congr (fun i => (script i).symm) (fun i => (output i).symm)

end GI.LogSquared.Wide.Wire.LinearPlay
end
