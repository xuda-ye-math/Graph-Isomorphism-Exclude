module

public import Isomorphism.LogSquared.ProjectionRAM.Port

@[expose] public section

/-! # Uniform execution of every bounded comparison on any one-position input -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Window
open GI.LogSquaredBudget (power sum constant coefficient)
open GI.Quartic.Table.Lower.Segments
namespace WindowCall
variable {a b n : ℕ} {p : Program}

structure Request where
  width : ℕ
  task : GI.Faithful.Window.Task
  square : task.n ≤ width^2
  short : task.gens.length ≤ task.n^2

variable (K : Cyclic.Block)
def Request.event (q : Request) : Bits × Bits :=
  (q.task.encode,q.task.respond (K.solve q.width q.task q.square q.short))

structure Visit (l : ℕ) where
  d : ℕ
  N : ℕ
  q : Request
  small : q.width ≤ Listed.limit d N l

namespace Visit

variable {l : ℕ}

theorem scaleOK (l : ℕ) (f : ℕ) :
    Paid (Visit.N (l := l)) Visit.d (fun v => LogSquared.scale v.q.width ^ f) :=
  ⟨_,_,fun v => Listed.fee_limit v.small f⟩

theorem size (l : ℕ) : Paid (Visit.N (l := l)) Visit.d (fun v => v.q.task.encode.length) := by
  have width : Paid (Visit.N (l := l)) Visit.d (fun v => v.q.width) :=
    (scaleOK l 1).mono fun v => by
      rw [pow_one]
      exact (Nat.le_add_right _ 2).trans (Scales.mk _).degree_le_P
  have size := (Paid.const _ _ 16).add ((width.pow 2).mono
    (g := fun v => v.q.task.n) (fun v => v.q.square))
  exact (size.pow 11).mono fun v => HJ.quadratic_request _ v.q.short

theorem program (h : LogSquaredWindow.OnLayer (ports k) K p) (l : ℕ) :
    Implements k (Visit.N (l := l)) Visit.d (fun v => header v.d v.q.task.encode)
      (fun v => (v.q.event K).2) := by
  have strip : Transform (fun v : Visit l => header v.d v.q.task.encode)
      (fun v => v.q.task.encode) := fun f hw =>
    (readNat (n := fun i => (f i).d) (x := fun i => (f i).q.task.encode) hw).2
  obtain ⟨m,c,r,run⟩ := strip.program
  let C := Paid.const (Visit.N (l := l)) Visit.d
  have bytes : Paid (Visit.N (l := l)) Visit.d
      (fun v => (header v.d v.q.task.encode).length + 1) := by
    apply ((Paid.scale _ _).add (size l)).mono
    intro v
    rw [header,List.length_append,Codec.nat_length]
    have : v.d + 2 ≤ (Scales.mk v.d).P := (Scales.mk v.d).degree_le_P
    omega
  have u := scaleOK l K.fee
  obtain ⟨a,b,paid⟩ := ((C 1).add ((C c).mul (bytes.pow r))).add
    (((C 1).add u).add (((C 10).mul u).add (C 3)))
  refine ⟨(m k).seq (restore p),a,b,fun v s high clean => ?_⟩
  have child := charge (k := k) (p := p) (u := v.q.task.encode) (v := (v.q.event K).2)
    (n := LogSquared.scale v.q.width ^ K.fee) (h _ _ v.q.square v.q.short)
  exact ((run k v s high).seq (child s high clean)).mono (paid v)

end Visit
end WindowCall

end GI.LogSquared.ProjectionRAM
end
