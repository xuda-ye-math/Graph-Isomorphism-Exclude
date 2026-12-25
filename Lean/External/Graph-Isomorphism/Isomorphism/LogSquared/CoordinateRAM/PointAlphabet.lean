module

public import Isomorphism.LogSquared.CoordinateRAM.PointRepresentatives

@[expose] public section

/-! # Recover the exact restricted letter generators at an active slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape
open GI.Position.Batches GI.Vector.Coordinates
open GI.RAM.First.Atom
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (hc : ∀ i, compress (y i).D (a i))

include h ha

theorem fixedLetter (g : ∀ i, (y i).D.slotFix (a i))
    (hg : Scan.Table Γ (fun i => (y i).act (g i).val)) :
    Scan.Table Γ (k := fun i => Physical.count (y i).D (a i) (hc i))
      (fun i => letterPerm (y i).D (a i) (hc i) (g i)) := by
  let n := fun i => Physical.count (y i).D (a i) (hc i)
  let u := fun i => letterPerm (y i).D (a i) (hc i) (g i)
  have hn := letterCount (layers h) a ha h.degree hc
  have t := transportLetter ((layers h).liftFin n) (fun z => a z.1) (ha.liftFin n)
    (h.degree.liftFin n) (fun z => hc z.1) (fun z => (g z.1).val) (Word.liftFin hg n)
    (fun z => a z.1) (ha.liftFin n) (fun z => (y z.1).D.slot_fixed _ (g z.1))
    (fun z => hc z.1) Sigma.snd (Num.finIndex Γ n)
  have back : Scan.Table Γ (fun i => (u i)⁻¹) := by
    refine Scan.table (p := fun i => (u i)⁻¹) hn ?_
    apply t.congr
    intro z
    exact congrArg (fun p : GI.Faithful.Perm (n z.1) => (p z.2).val)
      (letterMove_stabilizer (y z.1).D (a z.1) (hc z.1) (g z.1))
  exact Word.congr (back.inv hn) fun i => congrArg (Codec.permutation _).put (inv_inv (u i))

theorem alphabet :
    PermList Γ (fun i => (stabRows (y i).N.gens (RightAction.ofPerm (y i).D.activePerm)
      (a i)).map (letterPerm (y i).D (a i) (hc i))) := by
  let l := fun i => stabRows (y i).N.gens (RightAction.ofPerm (y i).D.activePerm) (a i)
  let f := fun i (x : (y i).D.slotFix (a i)) => (y i).act x.val
  have v : PermList Γ (fun i => (l i).map (f i)) := by
    apply Word.congr ((layers h).activeStabilizer a ha)
    intro i
    apply congrArg (Codec.permutation _).list.put
    have eq : (l i).map Subtype.val = Sift.stabilizerList
        (RightAction.ofPerm (y i).D.activePerm) (a i) (y i).N.gens := by
      unfold l stabRows
      rw [List.map_pmap]
      exact (List.pmap_eq_map (f := id) _).trans (List.map_id _)
    exact (congrArg (List.map (y i).act) eq.symm).trans (List.map_map ..)
  let n := fun i => (l i).length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Probe.mapTables (l := l) (fun i => letterPerm (y i).D (a i) (hc i))
    (Probe.count (l := l) (f := f) v)
  exact fixedLetter (h.pull _ inc) (fun z => a z.1) (ha.liftFin n) (fun z => hc z.1)
    (fun z => (l z.1).get z.2) (Probe.entries (l := l) (f := f) v h.data.degree)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
