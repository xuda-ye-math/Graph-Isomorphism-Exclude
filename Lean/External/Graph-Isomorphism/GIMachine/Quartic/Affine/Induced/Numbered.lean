module

public import GIMachine.Quartic.Affine.Descent.View
public import GIReduce.Vector.Affine.Assembly.Pull

@[expose] public section

/-!
# Compatibility with the ordered affine base

The ordered domain in a view has no duplicate points. Its numbering
therefore agrees exactly with the numbering used by paired sifting.
This preserves the ordered generators, including the kernel list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent.View

open GI.Faithful GI.Vector.Affine

variable {p d m n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}

theorem number_eq {u : M.G →* Perm (Fintype.card P)} (v : View M u) :
    M.number = v.e := by
  have hd : M.points.Nodup := List.Nodup.of_map _
    (v.points.symm ▸ List.nodup_finRange _)
  have he : M.domain.points.map v.e = List.finRange (Fintype.card P) := by
    change M.points.dedup.map v.e = _
    rw [List.dedup_eq_self.mpr hd,v.points]
  apply Equiv.ext
  intro y
  let j : Fin (Fintype.card P) := M.number y
  have hj : j.val < M.domain.points.length := by rw [M.domain.length]; exact j.isLt
  have hv : M.domain.points[j.val] = y :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (M.domain.covers y))
  have hj' : j.val < (M.domain.points.map v.e).length := by rw [List.length_map]; exact hj
  have hy : (M.domain.points.map v.e)[j.val] = v.e y := by rw [List.getElem_map,hv]
  apply Fin.ext
  simpa only [he,List.getElem_finRange,Fin.val_cast] using congrArg Fin.val hy

theorem numbered_eq {u : M.G →* Perm (Fintype.card P)} (v : View M u) :
    M.numbered.toPerm = u := by
  change M.number.permCongrHom.toMonoidHom.comp M.π.toPerm = _
  rw [v.number_eq,v.numbered]

theorem lifts_eq {u : M.G →* Perm m} (v : View M u) (f : M.G →* Perm n) :
    M.lifts f = Lifts.compute u (MonoidHom.id _) v.faithful Function.injective_id f M.gens := by
  have he := v.size
  subst m
  have h := v.numbered_eq
  subst u
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Descent.View
