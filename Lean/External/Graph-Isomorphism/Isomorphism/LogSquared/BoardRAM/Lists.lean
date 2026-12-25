module

public import Isomorphism.LogSquared.BoardRAM.Enumerate
public import Isomorphism.LogSquared.BoardRAM.Directory
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Motion
public import GIReduce.Bound.LogSquared.Boards.Motion

@[expose] public section

/-! # Slot and letter directories for the common board action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Quartic.Large.Linear.Jobs.ChartRAM
open GI.Abelian.Preliminary
open GI.LogSquared.Boards

variable (x : Layer)

abbrev sys := Boards.system x.valid x.accepted x.common x.X.B x.gen
abbrev Slots := Boards.Slot x.board
abbrev Points := Boards.Point x.board

abbrev slotGrid (v : Layer) : Grid :=
  ⟨v.X.I,v.X.C.rows,(fun i => (v.board i).Index),
    fun i => List.finRange (v.board i).factors.maps.length⟩

abbrev pointGrid (v : Layer) : Grid :=
  ⟨v.X.I,v.X.C.rows,(fun i => (v.board i).Mark),fun i => (v.board i).points⟩

def slotInfo : (slotGrid x).Indexing where
  dec := inferInstanceAs (DecidableEq (Slots x))
  nodup := x.nodup.sigma fun _ => List.nodup_finRange _
  mem := mem_slots (sys x)
  row a := x.X.code a.1
  pos a := a.2.val
  unique := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hi ha
    obtain rfl := x.X.code_injective hi
    exact congrArg (Sigma.mk i) (Fin.ext ha)

def pointInfo : (pointGrid x).Indexing where
  dec := inferInstanceAs (DecidableEq (Points x))
  nodup := x.nodup.sigma fun i => (x.board i).points_nodup
  mem := mem_points (sys x)
  row p := x.X.code p.1
  pos p := ((x.board p.1).rank p.2).val
  unique := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hi ha
    obtain rfl := x.X.code_injective hi
    exact congrArg (Sigma.mk i) ((x.board i).rank.injective (Fin.ext ha))

abbrev slotsOf := (slotGrid x).directory (slotInfo x)
abbrev pointsOf := (pointGrid x).directory (pointInfo x)

theorem point_order (i : x.X.I) :
    (x.board i).points = List.ofFn (x.board i).rank.symm := by
  change _ = List.ofFn (x.board i).points.get
  rw [List.ofFn_get]

end GI.LogSquared.Wide.Wire.ShortBoards
end
