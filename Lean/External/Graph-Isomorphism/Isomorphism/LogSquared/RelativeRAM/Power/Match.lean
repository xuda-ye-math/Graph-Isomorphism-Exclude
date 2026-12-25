module

public import Isomorphism.LogSquared.RelativeRAM.Power.Allowed

@[expose] public section

/-! # Recovering the matched cosets and the first accepted representative -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
namespace Board
variable (b : Board)
abbrev R := b.x.D.base
abbrev degree := b.n + b.n*b.x.s
abbrev action := Blocks.number b.R b.n
abbrev emit (z : b.Match) := b.action z.coset.rep
end Board

namespace ScanGrid
variable {b : α → Board} (h : ScanGrid Γ b)
include h

theorem degree : Num Γ (fun i => (b i).degree) := h.count.add (h.count.mul h.size)

theorem first (l : ∀ i, List (b i).U) (hl : PermList Γ l)
    (v : ∀ i, (b i).Match) (r : ∀ i, List (b i).Match)
    (e : ∀ i, (b i).accept (l i) = v i :: r i) :
    Scan.Table Γ (fun i => (b i).key (v i)) := by
  choose j hj he using fun i => head_table _ _ _ (b i).key (e i)
  exact Word.congr ((h.allowed l hl).get h.count (i := j) ((Num.const Γ 0).congr
    fun i => (hj i).symm)) fun i => congrArg (Codec.permutation _).put (he i)

variable (v : ∀ i, (b i).Match) (hv : Scan.Table Γ (fun i => (b i).key (v i)))
include hv

theorem matched (j : ∀ i, (b i).Point) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (b i).x.coset ((v i).matched (j i))) := by
  have σ : Scan.Table Γ (fun i => (v i).σ) :=
    Word.congr (hv.inv h.count) fun i => congrArg (Codec.permutation _).put (inv_inv _)
  exact someWord (x := fun i => (b i).x) _ _
    (h.cell (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ j (fun i => (v i).σ (j i))
      hj (σ.apply (j := j) hj)) (fun i => (v i).matched_eq (j i))

theorem rep : Scan.Table Γ (fun i => (b i).emit (v i)) := by
  let n := fun i => (b i).n
  have k := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have c := k.matched (fun t => v t.1) (hv.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have r := Pullback.parts (Γ := Γ.bindFin n) (fun t => (b t.1).R.action) (fun t => (v t.1).matched t.2) k.size c
  let g := fun i => (⟨fun j => ((v i).matched j).rep,(b i).key (v i)⟩ :
    Wreath (b i).x.H (Fin (n i)))
  have out := ShortRead.row_table (q := n) (fun i => (b i).R) g h.size h.count ⟨hv,r.2⟩
  exact out

end ScanGrid

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
