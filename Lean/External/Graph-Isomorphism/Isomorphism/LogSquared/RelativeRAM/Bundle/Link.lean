module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Number

@[expose] public section

/-! # Transporting orbit indices along equivariant projections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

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
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags
abbrev Board.over (b : Board) {Y : Type} [DecidableEq Y] (Q : Star.Bundle b.ρ Y)
    (key : Y → Bits) : Board := ⟨b.x,b.n,b.ρ,Y,inferInstance,Q,key⟩

variable {b : α → Board} {Y : α → Type} [∀ i, DecidableEq (Y i)]
    {Q : ∀ i, Star.Bundle (b i).ρ (Y i)} {key : ∀ i, Y i → Bits}

theorem Access.project (h : Access Γ b)
    (r : Access Γ (fun i => (b i).over (Q i) (key i)))
    (u : ∀ i, (b i).P.Link (Q i))
    (map : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ a : ∀ i, (b (e i)).K, Word Δ (fun i => (b (e i)).key (a i)) →
        Word Δ (fun i => key (e i) ((u (e i)).key (a i)))) :
    LabelScheme.Parents Γ (fun i => (u i).layer.parent) := by
  let n := fun i => (b i).count
  let z := fun i : Σ a, Fin (n a) => (b i.1).rep i.2
  have w := (h.lift n).rep Sigma.snd (Num.finIndex Γ n)
  have f := map (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun i => (z i).1) (key_of w)
  apply Focus.vector_word (c := fun _ => Codec.nat)
    (v := fun i j => ((u i).layer.parent j).val) h.count
  apply Num.put
  apply ((r.lift n).number (fun i => ((u i.1).key (z i).1,(z i).2))
    ((row_of w).put.append f)).congr
  intro i
  apply congrArg Fin.val
  exact ((u i.1).at_cell (z i).1 (z i).2).symm.trans
    (congrArg (u i.1).up ((b i.1).read i.2))

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
