module

public import Isomorphism.LogSquared.BoardRAM.Images

@[expose] public section

/-! # Count owner incidences and panel columns on the short alphabet -/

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
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.Quartic.Focus

theorem owner_eq (x : Layer) (a : Fin (x.size * (Boards.width (sys x)))) :
    Wreath.disjointOwner x.num (Boards.width (sys x)) a = (finProdFinEquiv.symm a).1 := by
  change x.num (x.num.symm (finProdFinEquiv.symm a).1) = _
  exact x.num.apply_symm_apply _

namespace Read

variable {x : α → Layer} (h : Control Γ x)

include h

theorem incidence :
    Word Γ (fun i => (List.ofFn fun j => List.ofFn fun p =>
      decide (Wreath.disjointOwner (x i).num (Boards.width (sys (x i))) p = j) && true).flatten) := by
  let a := fun i => (x i).size
  let b := fun i => a i * (Boards.width (sys (x i)))
  let c := fun z : Σ i, Fin (a i) => b z.1
  have hj := (Num.finIndex Γ a).liftFin c
  have hp := Num.finIndex (Γ.bindFin a) c
  have hw := ((span h).liftFin a).liftFin c
  have ho := GI.RAM.Quartic.Focus.first (k := fun z => (x z.1.1).size) (w := Sigma.snd) hw hp
  apply GI.RAM.Quartic.Focus.square (f := fun i j p =>
    decide (Wreath.disjointOwner (x i).num (Boards.width (sys (x i))) p = j) && true)
    h.size (h.size.mul (span h))
  apply (sameIndex (i := fun z => (finProdFinEquiv.symm z.2).1) (j := fun z => z.1.2)
    ho hj).congr
  intro z
  simp only [ShortBoards.owner_eq,Bool.and_true,decide_eq_true_eq]

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

variable (S : ∀ i, GeneratorCoset (x i).X.H)
    (hs : PermList Γ (fun i => (S i).generators.map (x i).X.cover))
include hs

variable (T : ∀ i, GeneratorCoset (x i).X.H)
    (he : ∀ i, (x i).Xtop (S i) = (x i).Xtop (T i))

theorem panel_top :
    Column Γ (fun i => ShortBoards.presentation (x i) (U i) (S i))
      (fun i => ((x i).upper (U i) (T i)).action.comp ((thin (x i)).panel (he i)).top) :=
  ⟨h.data.topDegree.add (h.size.mul (span h)),h.data.topDegree,presentation h U hu S hs,
    Word.congr (h.projection U hu S hs) (fun i =>
      congrArg (Codec.permutation _).list.put (ShortBoards.panel_top (x i) (U i) (S i) (T i) (he i)).symm)⟩

theorem panel_moves :
    Column Γ (fun i => ShortBoards.presentation (x i) (U i) (S i))
      (fun i => ((thin (x i)).panel (he i)).action) :=
  ⟨h.data.topDegree.add (h.size.mul (span h)),h.size.mul (span h),presentation h U hu S hs,
    Word.congr (marks h (fun i => (S i).generators) hs) (fun i =>
      congrArg (Codec.permutation _).list.put (ShortBoards.panel_moves (x i) (U i) (S i) (T i) (he i)).symm)⟩

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
