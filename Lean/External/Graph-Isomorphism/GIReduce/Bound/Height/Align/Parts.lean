module

public import GIReduce.Bound.Height.Align.Output

@[expose] public section

/-!
# Kernels on the three scheduled parts

An inner action on one active simple coordinate is trivial exactly
at the identity of that coordinate. The old denominator is therefore
the entire kernel on the selected perfect part. On the complementary
perfect part and on the abelian part the action is trivial throughout.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer Subgroup

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

theorem marked_inner (w : F.Total) :
    w.val ∈ (F.marked b).ker ↔ ∀ a : F.Active b, F.axisMap a.val w = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hm a
    exact (F.fixedAt_inner b a w).mp (fun i => by rw [hm]; rfl)
  intro h
  apply Equiv.ext
  rintro ⟨a,i⟩
  exact (F.fixedAt_inner b a w).mpr (h a) i

theorem marked_perfect :
    (F.partSlice (some b)).group ⊓ (F.marked b).ker = j.cover.denominator := by
  apply le_antisymm
  · intro g hg
    let w : F.Total := ⟨g,F.partSlice_le _ hg.1⟩
    exact j.cover.ker_project.le
      ((F.active_zero b (w := w) hg.1).mp ((F.marked_inner b w).mp hg.2))
  exact le_inf (F.partSlice_full _) (F.marked_full b)

theorem marked_center : (F.partSlice none).group ≤ (F.marked b).ker := by
  intro g hg
  let w : F.Total := ⟨g,F.partSlice_le _ hg⟩
  exact (F.marked_inner b w).mpr (fun a => (F.axes_zero w).mpr hg a.val)

theorem marked_other (c : Bool) (hc : b ≠ c) :
    (F.partSlice (some c)).group ≤ (F.marked b).ker := by
  intro g hg
  let w : F.Total := ⟨g,F.partSlice_le _ hg⟩
  apply (F.marked_inner b w).mpr
  intro a
  exact ((F.partPre_iff (some c) w).mp hg).2 a.val
    (fun he => hc (a.property.symm.trans (Option.some.inj he)))

noncomputable def leftover : Slice j.base :=
  Slice.ofList j.base ((F.partSlice (some false)).group ⊔ (F.partSlice none).group)
    ((F.partSlice (some false)).gens ++ (F.partSlice none).gens)
    (by rw [listGroup_append,Slice.generated,Slice.generated])

theorem leftover_eq :
    F.leftover.group = (F.partSlice (some false)).group ⊔ (F.partSlice none).group := rfl

theorem leftover_le : F.leftover.group ≤ (F.marked true).ker :=
  sup_le (F.marked_other true false (by decide)) (F.marked_center true)

theorem leftover_sum :
    (F.partSlice (some true)).group ⊔ F.leftover.group = F.witnessSlice.group := by
  rw [F.leftover_eq,← sup_assoc,sup_comm _ (F.partSlice (some false)).group,F.scheduled_sum]

theorem marked_late : F.witnessSlice.group ⊓ (F.marked true).ker = F.leftover.group := by
  apply le_antisymm
  · intro g hg
    obtain ⟨u,hu,v,hv,he⟩ := mem_sup_of_normal_right.mp (F.leftover_sum.ge hg.1)
    have hk : u ∈ (F.marked true).ker :=
      ((F.marked true).ker.mul_mem_cancel_right (F.leftover_le hv)).mp (he.symm ▸ hg.2)
    have hd : u ∈ j.cover.denominator := (F.marked_perfect true).le ⟨hu,hk⟩
    exact he ▸ F.leftover.group.mul_mem (mem_sup_left (F.partSlice_full (some false) hd)) hv
  exact le_inf (le_sup_right.trans F.leftover_sum.le) F.leftover_le

end GI.Faithful.Ordinary.Frame
