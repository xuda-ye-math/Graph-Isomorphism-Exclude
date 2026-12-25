module

public import Isomorphism.LogSquared.BoardRAM.Lists
public import Isomorphism.LogSquared.LocalRAM.CoverOrbits

@[expose] public section

/-! # Both orbit computations use the whole input group -/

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
open GI.Quartic.OrdinaryRAM.Regular
open GI.Tables GI.Tables.Fixed GI.LogSquared.Feedback
open GI.RAM.ShortRead

variable (x : Layer) (hm : x.X.MaskSpec)

abbrev orbitSystem {n : ℕ} (a : RightAction x.X.H (Fin n)) : Orbits.System where
  v := x.X.view hm
  n := n
  ρ := a
  U := ⊤
  gens := x.X.B
  generates := x.gen

abbrev positionsOf := orbitSystem x hm (Boards.positions (sys x))
abbrev lettersOf := orbitSystem x hm (Boards.action (sys x))

theorem same_iff (p q : Points x) :
    Same (sys x) p q ↔ (lettersOf x hm).labels (pointNumber (sys x) p) =
      (lettersOf x hm).labels (pointNumber (sys x) q) := by
  let _ := OrbitLayer.test (Boards.action (sys x)) x.X.B x.gen
  rw [same_marks]
  exact (BlockIndex.code_eq _ _ _).symm

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace Read
variable {x : α → Layer} (h : Control Γ x)
include h

theorem pull {f : β → α} (k : Inclusion Γ Δ f) : Control Δ (fun j => x (f j)) :=
  ⟨Data.of_word (h.data.word.weaken k),fun j => h.mask (f j),h.work.weaken k⟩

theorem orbits {n : α → ℕ} (a : ∀ i, RightAction (x i).X.H (Fin (n i)))
    (hn : Num Γ n)
    (act : ∀ {β : Type} {Δ : Formula.Context β} {f : β → α}, Inclusion Γ Δ f →
      ∀ g : ∀ i, (x (f i)).X.H, Scan.Table Δ (fun i => (x (f i)).X.cover (g i)) →
      Scan.Table Δ (fun i => (a (f i)).toPerm (g i))) :
    Orbits.Known Γ (fun i => orbitSystem (x i) (h.mask i) (a i)) :=
  ⟨h.data.degree,hn,h.data.columns.full,fun k g hg => act k g hg⟩

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
