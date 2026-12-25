module

public import GIMachine.First.Direct.Data
public import GIReduce.Table.Fixed.Joint.Stabilizer

@[expose] public section

/-!
# Single-coordinate membership by a row action

Inserting an element in the chosen copy of the simple factor amounts
to conjugating its lift by the corresponding orbit representative.
The lower kernel fixes every row, so any lift tests the same stabilizer.
-/

namespace GI.RAM.First.Direct.Mask

open GI.Tables GI.Tables.Fixed.Joint GI.Tables.Label GI.Tables.Label.Decode

variable {d s v : ℕ} {H : Type} [Group H] {u : Section d s H}
    (w : u.Seed) (hv : 7 ≤ v) (j : w.T ≃* Alt v) (k : w.Index)

theorem insert (t : w.T) :
    (w.letters hv j).coordinates.symm (Factors.single k (j t)) = w.insert k t := by
  change w.bundle.pack (fun i => j.symm (Factors.single k (j t) i)) = w.bundle.inc k t
  rw [← w.bundle.pack_single]
  apply congrArg w.bundle.pack
  funext i
  by_cases h : i = k
  · subst i
    rw [Factors.single_apply, j.symm_apply_apply, Pi.mulSingle_eq_same]
  have elsewhere : Factors.single k (j t) i = 1 := Pi.mulSingle_eq_of_ne h _
  rw [elsewhere, map_one, Pi.mulSingle_eq_of_ne h]

theorem fixes (g : w.K) :
    j (u.project.subgroupMap w.K g) ∈ Marks.piece (u.M (w.letters hv j).coordinates) k ↔
      u.source.toPerm (u.move (w.pos k) g.val).val u.row = u.row := by
  change u.bar.act u.row ((w.letters hv j).coordinates.symm
    (Factors.single k (j (u.project.subgroupMap w.K g)))).val = u.row ↔ _
  erw [insert w hv j k (u.project.subgroupMap w.K g)]
  change u.bar.act u.row (u.shift (w.pos k) (u.project g.val)).val = u.row ↔ _
  rw [← u.move_project]
  change u.bar.act u.row (QuotientGroup.mk' u.B (u.move (w.pos k) g.val).val) = _ ↔ _
  rw [u.bar_act]
  exact u.source.act_eq_iff _ _ _

theorem triple_iff (l : List w.K)
    (cover : ∀ t : w.T, (j t).val.IsThreeCycle → t ∈ l.map (u.project.subgroupMap w.K))
    (x y z : Fin v) :
    Simple.Support.triple (Marks.piece (u.M (w.letters hv j).coordinates) k) x y z ↔
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∃ i : Fin l.length,
        (j (u.project.subgroupMap w.K (l.get i))).val = Equiv.swap x y * Equiv.swap x z ∧
        u.source.toPerm (u.move (w.pos k) (l.get i).val).val u.row = u.row := by
  constructor
  · rintro ⟨hxy, hxz, hyz, t, ht, he⟩
    change t.val = Equiv.swap x y * Equiv.swap x z at he
    have three : (j (j.symm t)).val.IsThreeCycle := by
      erw [j.apply_symm_apply, he]
      exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hxy hxz hyz
    obtain ⟨g, hg, eg⟩ := List.mem_map.mp (cover _ three)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    refine ⟨hxy, hxz, hyz, i, ?_, (fixes w hv j k _).mp ?_⟩
    · erw [eg, j.apply_symm_apply, he]
    · erw [eg, j.apply_symm_apply]
      exact ht
  · rintro ⟨hxy, hxz, hyz, i, he, hfix⟩
    exact ⟨hxy, hxz, hyz, _, (fixes w hv j k _).mpr hfix, he⟩

end GI.RAM.First.Direct.Mask
