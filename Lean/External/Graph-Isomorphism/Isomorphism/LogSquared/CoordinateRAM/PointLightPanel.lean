module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightMove
public import Isomorphism.LogSquared.CoordinateRAM.PointNameNode
public import Isomorphism.LogSquared.SubsetRAM.Merge

@[expose] public section

/-! # Instantiate the complete subset solver on the ordered light positions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.LogSquared.Positions.Mixed (limit level)
attribute [local instance] pointType ambientEq
variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    (h : Names Γ x)
    (B : ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ m i)
    (L : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    (hs : PermList Γ (fun i => ((x i).initialList (L i).slots).map (x i).stabilizerAction))

def lightDeck (a : PointBoard) : Cover.Board where
  X := a.LightSite
  d := a.lightPlaces

def lightTask (a : PointBoard) [Fintype a.I] {r : ℕ}
    (l : LinearLayout a.A a.w a.u r a.p) : SubsetPlay.Task where
  G := a.fixedGroup
  domain := a.lightDeck
  action := a.lightAction
  width := a.points.length
  act := a.stabilizerAction
  faithful := a.upper_injective.comp a.fixedGroup.subtype_injective
  gens := a.initialList l.slots
  top := by
    let _ := a.upper_finite
    exact initial_generated a.D a.upper.subtype a.sources a.sources_top l.slots
  intersection := namesIntersection a.D l a.s

include h B hs in
theorem Names.panel : SubsetPlay.Input Γ (fun i => (x i).lightTask (L i)) where
  count := h.lightCount
  width := h.total
  power := h.lightPower B
  actual := hs
  motion {_} {_} {_} j k hk g hg := (h.pull j).moveLight k hk g hg
  meetPair {_} {_} {e} j q hl hr := by
    obtain ⟨m,hm,le⟩ := B
    exact (h.toLengths.pull j).nameMeet ⟨_,hm.weaken j,fun i => le (e i)⟩
      (fun i => L (e i)) q hl hr

abbrev Batches (a : PointBoard) (r : ℕ) :=
  Tables.Subset.Cells a.fixedGroup (Short a.A a.w a.u r)

def paddedLight (a : PointBoard) [Fintype a.I] {r : ℕ}
    (l : LinearLayout a.A a.w a.u r a.p) (c : a.Batches r) :
    SubsetPlay.Matrix (a.lightTask l) :=
  @Tables.Subset.pad _ _ _ (a.initialList l.slots)
    (fun k : Finset a.LightSite => k.card ≤ limit r (level a.u)) (fun _ => Nat.decLe _ _) c

theorem relaxed_table (a : PointBoard) [Fintype a.I] {r : ℕ}
    (l : LinearLayout a.A a.w a.u r a.p) (c : a.upper → a.Batches r) (t : a.upper) :
    a.relaxed l c (namesIntersection a.D l a.s) t =
      (Tables.Subset.solve a.lightAction a.lightPlaces (a.initialList l.slots)
        (a.paddedLight l (c t))).run (namesIntersection a.D l a.s) := rfl

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
