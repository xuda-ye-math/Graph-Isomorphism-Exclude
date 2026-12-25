module

public import GIReduce.Bound.Height.Frame

@[expose] public section

/-!
# Lattice identities for assembled subgroups

Assembly preserves joins with normal subgroups and all binary meets.
The bottom subgroup on the product lifts to the original denominator.
These facts give the two complements in the original ambient cover.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Faithful.Layer Subgroup

variable {d : ℕ} {j : Internal d} (F : Frame j) (A B : ∀ i, Subgroup (F.Part i))

theorem bundle_mono (h : ∀ i, A i ≤ B i) : F.bundle A ≤ F.bundle B :=
  Subgroup.map_mono (fun x hx => (F.family_iff B x).mpr
    (fun i => h i ((F.family_iff A x).mp hx i)))

theorem bundle_inf :
    F.bundle A ⊓ F.bundle B = F.bundle (fun i => A i ⊓ B i) := by
  rw [bundle,bundle,← Subgroup.map_inf _ _ _ F.kernel.subtype_injective,bundle]
  congr 1
  ext x
  rw [Subgroup.mem_inf,F.family_iff,F.family_iff,F.family_iff]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem bundle_bot : F.bundle (fun _ => ⊥) = j.cover.denominator := by
  refine le_antisymm ?_ (F.bundle_full _)
  rintro _ ⟨k,hk,rfl⟩
  apply j.cover.ker_project.le
  exact (F.separate k).mp fun i => congrArg Subtype.val
    (mem_bot.mp ((F.family_iff _ _).mp hk i))

theorem bundle_top : F.bundle (fun _ => ⊤) = F.kernel := by
  refine le_antisymm (F.bundle_inside _) ?_
  intro k hk
  exact (F.bundle_iff _ ⟨k,hk⟩).mpr (fun _ => mem_top _)

theorem bundle_sup [∀ i, (A i).Normal] :
    F.bundle A ⊔ F.bundle B = F.bundle (fun i => A i ⊔ B i) := by
  apply le_antisymm (sup_le (F.bundle_mono _ _ (fun _ => le_sup_left))
    (F.bundle_mono _ _ (fun _ => le_sup_right)))
  rintro _ ⟨k,hk,rfl⟩
  have h (i : Fin F.m) : ∃ a ∈ A i, ∃ b ∈ B i, a*b = F.localMap i k :=
    mem_sup_of_normal_left.mp ((F.family_iff _ _).mp hk i)
  choose a ha b hb he using h
  obtain ⟨x,hx⟩ := F.components_surjective a
  have h₁ (i : Fin F.m) : F.localMap i x = a i := congrFun hx i
  have hx' : x.val ∈ F.bundle A :=
    (F.bundle_iff A x).mpr (fun i => (h₁ i).symm ▸ ha i)
  have hy' : (x⁻¹*k : F.kernel).val ∈ F.bundle B := by
    apply (F.bundle_iff _ _).mpr
    intro i
    rw [map_mul,map_inv,h₁,← he i,inv_mul_cancel_left]
    exact hb i
  have hm : x.val * (x⁻¹*k : F.kernel).val ∈ F.bundle A ⊔ F.bundle B :=
    Subgroup.mul_mem _ ((show F.bundle A ≤ F.bundle A ⊔ F.bundle B from le_sup_left) hx')
      ((show F.bundle B ≤ F.bundle A ⊔ F.bundle B from le_sup_right) hy')
  simpa using hm

theorem scheduled_sum :
    (F.partSlice (some false)).group ⊔ (F.partSlice (some true)).group ⊔
      (F.partSlice none).group = F.witnessSlice.group := by
  rw [F.partSlice_eq,F.partSlice_eq,F.partSlice_eq,F.witnessSlice_eq]
  change F.bundle _ ⊔ F.bundle _ ⊔ F.bundle _ = F.bundle _
  rw [F.bundle_sup,F.bundle_sup]
  exact congrArg F.bundle (funext fun i => GI.Height.parts (F.Part i))

theorem scheduled_meet :
    (F.partSlice (some false)).group ⊓ ((F.partSlice (some true)).group ⊔
      (F.partSlice none).group) = j.cover.denominator := by
  rw [F.partSlice_eq,F.partSlice_eq,F.partSlice_eq]
  change F.bundle _ ⊓ (F.bundle _ ⊔ F.bundle _) = _
  rw [F.bundle_sup,F.bundle_inf]
  apply Eq.trans _ F.bundle_bot
  exact congrArg F.bundle (funext fun i => GI.Height.parts_split (F.Part i))

theorem scheduled_center :
    ((F.partSlice (some false)).group ⊔ (F.partSlice (some true)).group) ⊓
      (F.partSlice none).group = j.cover.denominator := by
  rw [F.partSlice_eq,F.partSlice_eq,F.partSlice_eq]
  change (F.bundle _ ⊔ F.bundle _) ⊓ F.bundle _ = _
  rw [F.bundle_sup,F.bundle_inf]
  apply Eq.trans _ F.bundle_bot
  exact congrArg F.bundle (funext fun i => GI.Height.parts_center (F.Part i))

end GI.Faithful.Ordinary.Frame

