module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Search.Orbit
public import GIMachine.First.Maximal.Numbering
public import GIMachine.First.Atom.Rename.Labels

@[expose] public section

/-!
# Equality on the maximal blocks of the moved orbit

The class index computed by the partition machine is used for
equality only. Numbering the quotient from the same representative
list as the orbit avoids assumptions on the internal quotient order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

open GI.Tables

namespace Track

variable (t : Track)

abbrev R := GI.Blocks.partition t.ρ t.xs t.p.rows t.full
abbrev Y := Quotient t.R
abbrev τ := GI.Blocks.blockAction t.ρ t.xs t.p.rows t.full (internal_generated _)
abbrev ys := GI.Blocks.blockPoints t.ρ t.xs t.p.rows t.full
abbrev first : t.Y := Quotient.mk t.R t.start

theorem cover : ∀ y, y ∈ t.ys :=
  GI.Blocks.blockPoints_cover _ _ _ _

theorem classes :
    t.reps.map (t.τ.act t.first) = t.ys := by
  unfold ys GI.Blocks.blockPoints xs Selection.points
  rw [List.map_map]
  rfl

abbrev B : Labels :=
  ⟨t.p.J,t.Y,t.τ,t.first,t.reps,fun y => t.classes.symm ▸ t.cover y,t.p.a.n,t.p.jact⟩

def relation : Setoid (Fin t.A.m) where
  r i j := t.R (t.A.number.symm i) (t.A.number.symm j)
  iseqv := ⟨fun _ => t.R.refl _,t.R.symm,t.R.trans⟩

instance dec : DecidableRel t.relation.r :=
  fun i j => inferInstanceAs (Decidable (t.R (t.A.number.symm i) (t.A.number.symm j)))

theorem search (i j : Fin t.A.m) :
    (i,j) ∈ GI.Blocks.search (RightAction.ofPerm t.A.label) (List.finRange t.A.m) t.p.rows ↔
      t.relation i j := by
  have h := First.Maximal.Same.search t.p.rows t.order t.moved_rank
    (t.A.number.symm i) (t.A.number.symm j)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  exact h.symm

abbrev parent := First.Maximal.parent t.relation

theorem parent_eq (g k : t.p.J) :
    t.parent (t.A.number (t.A.point g)) = t.parent (t.A.number (t.A.point k)) ↔
      t.B.point g = t.B.point k := by
  rw [parent,First.Maximal.parent,First.Maximal.parent,Fin.val_inj,BlockIndex.index_eq]
  change t.R (t.A.number.symm (t.A.number (t.A.point g)))
    (t.A.number.symm (t.A.number (t.A.point k))) ↔
    Quotient.mk t.R (t.A.point g) = Quotient.mk t.R (t.A.point k)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Quotient.eq]

end Track
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

