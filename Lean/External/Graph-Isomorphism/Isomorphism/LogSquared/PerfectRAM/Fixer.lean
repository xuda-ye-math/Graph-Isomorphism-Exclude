module

public import Isomorphism.LogSquared.PerfectRAM.Conjugate
public import Isomorphism.LogSquared.PerfectRAM.Stabilizer

@[expose] public section

/-! # Ordered stabilizer generators at any factor label -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace Source

variable (u : Source) (j : u.w.Row)

abbrev loop := (u.act).comp (u.fixer j).subtype
abbrev loops := u.w.localGens (u.label j)

end Source

open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.ShortRead

namespace Fields
variable {u : α → Source} (h : Fields Γ u)
    (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))

include h hj

theorem matches_label :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => (u i).w.labels)
      (fun i => (u i).label (j i)) (fun i => (u i).act) := by
  intro β Δ e r hr g f hg hf
  let h' := h.seed.pull e r hr
  let j' := fun a => j (e a)
  have hj' := hj.pull e r hr
  apply (bit_eq_num (h'.moved j' hj' g hg) (h'.moved j' hj' f hf)).congr
  intro i
  exact congrArg bit (propext (Fin.val_inj.trans (u (e i)).w.index.injective.eq_iff))

theorem local_list : PermList Γ (fun i => ((u i).w.labelGens ((u i).label (j i))).map
    ((u i).act)) := by
  have size : Num Γ (fun i => Fintype.card (u i).w.Index) :=
    h.seed.rows.congr fun i => ((Fintype.card_congr (u i).w.index).trans (Fintype.card_fin _)).symm
  have s := (GI.RAM.QuarticProjection.Cyclic.transversal
    (ρ := fun i => (u i).w.labels) (x := fun i => (u i).label (j i))
    (u := fun i => (u i).act) (fun i => (u i).N.gens)
    h.seed.degree size (h.matches_label j hj) h.seed.perms).2
  apply Word.congr (s.compressed h.seed.degree)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (u i).N.domain ((u i).act) (u i).view.faithful _).symm

theorem loops : PermList Γ (fun i => ((u i).loops (j i)).map ((u i).loop (j i))) := by
  apply Word.congr (h.local_list j hj)
  intro i
  dsimp only
  apply congrArg (Codec.permutation _).list.put
  rw [Source.loops,Seed.localGens,asMembers,List.map_map]
  exact (List.attach_map_val (l := (u i).w.labelGens ((u i).label (j i)))
    (f := (u i).act)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
