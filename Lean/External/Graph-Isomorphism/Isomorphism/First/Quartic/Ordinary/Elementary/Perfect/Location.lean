module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Position
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Stabilizer

@[expose] public section

/-!
# Computing local and global row indices

Global indices are read directly from the ordered roster. The inverse
conversion uses uniqueness of the position with a given global index,
so the order of the orbit representatives is not involved.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace Source

variable (u : Source) (a : u.Orbit)

theorem original_eq (j : u.Position a) (i : Fin (u.width a)) :
    (u.original a i).val = (u.row a j).val ↔ i = u.rank a j := by
  rw [Fin.val_inj,original,row,row,u.w.index.injective.eq_iff,Subtype.val_inj]
  exact (u.rank a).symm_apply_eq

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem roster (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val)) :
    Word Γ (fun i => Codec.nat.list.put ((u i).roster (a i))) := by
  let n := fun i => (u i).w.points.length
  have hp := (h.orbits.liftFin n).parent Sigma.snd (Num.finIndex Γ n)
  have hr : Num (Γ.bindFin n) (fun j => (u j.1).lookup j.2.val) :=
    hp.congr (fun j => ((u j.1).lookup_eq j.2).symm)
  exact (Align.points_word (f := fun i => (u i).lookup) h.seed.rows ha hr).congr
    fun i => congrArg Codec.nat.list.put ((u i).roster_eq (a i))

theorem width (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => (u i).width (a i)) :=
  (Restrict.count_num (h.roster a ha)).congr fun i => (u i).roster_length (a i)

theorem original (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (j : ∀ i, Fin ((u i).width (a i))) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((u i).original (a i) (j i)).val) :=
  (Restrict.atIndex_num (h.roster a ha) hj).congr fun i => (u i).roster_at (a i) (j i)

theorem rank (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (j : ∀ i, (u i).Position (a i)) (hj : Num Γ (fun i => ((u i).row (a i) (j i)).val)) :
    Num Γ (fun i => ((u i).rank (a i) (j i)).val) := by
  let n := fun i => (u i).width (a i)
  have h' := h.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
  have hrow := h'.original (fun t => a t.1) (ha.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact Rows.RowMarks.locate (h.width a ha) _
    ((bit_eq_num hrow (hj.liftFin n)).congr (fun t =>
      congrArg bit (propext ((u t.1).original_eq (a t.1) (j t.1) t.2))))

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
