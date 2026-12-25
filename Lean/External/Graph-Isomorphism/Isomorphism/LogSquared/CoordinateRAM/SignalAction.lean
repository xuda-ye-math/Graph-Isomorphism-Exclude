module

public import Isomorphism.LogSquared.CoordinateRAM.SignalRead
public import GIReduce.LogSquared.Coordinates.AtomAction

@[expose] public section

/-! # Recover the stationary permutation and all its observations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (g : ∀ i, stabilizerAt (y i) (r i)) (hg : Scan.Table Γ (fun i => rowAct (y i) (r i) (g i)))
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (hc : ∀ i, compress (y i).D (a i))
    (hf : ∀ i, (y i).D.activePerm (g i).val (a i) = a i)

include h hg ha in

theorem actionAtFixed :
    Scan.Table Γ (k := fun i => Physical.count (y i).D (a i) (hc i)) (fun i => ((rankedRow r i).localAction (g i) (a i) (hc i) (hf i)).val) := by
  let n := fun i => Physical.count (y i).D (a i) (hc i)
  let u := fun i => ((rankedRow r i).localAction (g i) (a i) (hc i) (hf i)).val
  have hn := letterCount (layers h) a ha h.degree hc
  have t := transportLetter ((layers h).liftFin n) (fun z => a z.1) (ha.liftFin n)
    (h.degree.liftFin n) (fun z => hc z.1) (fun z => (g z.1).val) (Word.liftFin hg n)
    (fun z => a z.1) (ha.liftFin n) (fun z => hf z.1) (fun z => hc z.1) Sigma.snd
    (Num.finIndex Γ n)
  have back : Scan.Table Γ (fun i => (u i)⁻¹) := by
    refine Scan.table (p := fun i => (u i)⁻¹) hn ?_
    apply t.congr
    intro z
    exact congrArg (fun p : GI.Faithful.Perm (n z.1) => (p z.2).val)
      ((rankedRow r z.1).local_inverse (g z.1) (a z.1) (hc z.1) (hf z.1)).symm
  exact Word.congr (back.inv hn) fun i => congrArg (Codec.permutation _).put (inv_inv (u i))

theorem observation : ReadsObservation := by
  intro α Γ y h r hr g hg a ha hc hf
  let n := fun i => Physical.count (y i).D (a i) (hc i)
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let B := fun i => Physical.retained (y i).D (y i).covers (y i).main (r i) (a i) (hc i)
  let J := fun i => Native.Row.ambient (C := (y i).D) (a i) (hc i)
  let u := fun i => (rankedRow r i).localAction (g i) (a i) (hc i) (hf i)
  have hn := letterCount (layers h) a ha h.degree hc
  have seen (j : Fin 4) : Num (Γ.bindFin n) (fun b => bit (b.2 ∈ B b.1 j)) := by
    have z := h.pull _ inc
    exact retainedAt z (chartWidths z) (fun b => r b.1) (hr.liftFin n)
      (fun b => a b.1) (ha.liftFin n) (fun b => hc b.1)
      (fun _ => j) (Num.const _ j.val) Sigma.snd (Num.finIndex Γ n)
  exact readsSignal (n := n) B seen hn J u (actionAtFixed h r g hg a ha hc hf)

theorem rowRestriction : ReadsCut := readCut (atomsFromObservations observation)

theorem render_branch (branch : ReadsBranch) : Renders :=
  render_observed observation branch

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
