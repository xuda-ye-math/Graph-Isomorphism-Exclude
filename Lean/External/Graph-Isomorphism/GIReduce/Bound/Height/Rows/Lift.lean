module

public import GIReduce.Bound.Height.Rows.Part

@[expose] public section

/-!
# Generators supported on individual simple factors

Every isolated lift belongs to its scheduled part. The selected
axis maps consequently give a surjective product map onto the
numbered simple factors of that part.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Height.Compute Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

theorem isolate_mem (x : F.Axis) (u : F.Atom x) :
    F.isolate x u ∈ F.partPre (some (F.axisLate x)) := by
  rw [F.partPre_iff]
  refine ⟨fun _ i => ?_,fun a ha => F.isolate_away x a (fun h => ha (by rw [h])) u⟩
  obtain ⟨k,t⟩ := x
  let q := (F.factors k).lift (F.heightDomain.restrict _) (F.filtration k).roots t u
  by_cases hk : k = i
  · subst i
    have h : (F.filtration k).projection (F.localize k (F.raiseSlot k q)) =
        (F.filtration k).projection q := Subtype.ext (F.localize_raise _ _)
    rw [show F.isolate ⟨k,t⟩ u = F.raiseSlot k q from rfl,h]
    exact Subgroup.map_derivedSeries_le_derivedSeries _ 1 ⟨q,
      (F.factors k).lift_derived _ _ (F.filtration k).roots_eq _ _,rfl⟩
  rw [show (F.filtration i).projection (F.localize i (F.isolate ⟨k,t⟩ u)) = 1 from
    Subtype.ext (F.localize_other k i hk q)]
  exact one_mem _

noncomputable def unitLift (a : F.Active b) (u : F.Atom a.val) : F.partPre (some b) :=
  ⟨F.isolate a.val u,by
    have ht := F.isolate_mem a.val u
    rwa [a.property] at ht⟩

noncomputable def activeMap (a : F.Active b) : F.partPre (some b) →* F.Atom a.val :=
  (F.axisMap a.val).comp (F.partPre (some b)).subtype

theorem unitLift_here (a : F.Active b) (u : F.Atom a.val) :
    F.activeMap b a (F.unitLift b a u) = u := F.isolate_here _ _

theorem unitLift_away (a c : F.Active b) (h : a ≠ c) (u : F.Atom a.val) :
    F.activeMap b c (F.unitLift b a u) = 1 :=
  F.isolate_away a.val c.val (Subtype.val_injective.ne h) u

theorem active_onto (a : F.Active b) : Surjective (F.activeMap b a) :=
  fun x => ⟨_,F.unitLift_here _ _ x⟩

theorem active_distinct : Injective fun a => (F.activeMap b a).ker := by
  intro a c he
  by_contra hn
  obtain ⟨u,hu⟩ := exists_ne (1 : F.Atom a.val)
  have hm : F.unitLift b a u ∈ (F.activeMap b a).ker := he.ge (F.unitLift_away b a c hn u)
  exact hu ((F.unitLift_here b a u).symm.trans (MonoidHom.mem_ker.mp hm))

abbrev ActiveProduct := ∀ a : F.Active b, F.Atom a.val

noncomputable def toActive : F.partPre (some b) →* F.ActiveProduct b := MonoidHom.pi (F.activeMap b)

theorem toActive_onto : Surjective (F.toActive b) := by
  intro z
  have hz : Simple.OnDiagonals (F.activeMap b) Set.univ z := by
    intro a _ c _ f hf
    have he : (F.activeMap b a).ker = (F.activeMap b c).ker := by
      ext w
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← hf,map_eq_one_iff f f.injective]
    obtain rfl := F.active_distinct b he
    obtain ⟨w,hw⟩ := F.active_onto b a (z a)
    rw [← hw,hf]
  obtain ⟨w,_,hw⟩ := Simple.lift_diagonal (F.activeMap b) _ Set.finite_univ
    (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun a _ => F.active_onto b a)
    ⊤ (fun a _ => Subgroup.map_top_of_surjective _ (F.active_onto b a)) z hz
  exact ⟨w,funext fun a => hw a (Set.mem_univ _)⟩

end GI.Faithful.Ordinary.Frame

