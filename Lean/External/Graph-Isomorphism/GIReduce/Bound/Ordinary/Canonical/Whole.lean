module

public import GIReduce.Bound.Ordinary.Canonical.Frame
public import GIReduce.Bound.Ordinary.Trivial
public import GITheory.Group.Maps.Split.Lift

@[expose] public section

/-!
# Exact register lookup on a whole cover

The coordinate lift for the one-slot frame is the identity, including
on a nontrivial denominator. Its actual lookup table contains diagonal
pairs and independent left corrections. The paired sifter recovers the
original element exactly.
-/

namespace GI.Faithful.Ordinary

variable {d : ℕ} {j : Internal d}

namespace Frame

variable (F : Frame j) (i : Fin F.m) (u : F.kernel →* F.kernel)

theorem lookup_split (hu : ∀ k, F.lift i k = u k) : Paired.Split u (F.lookup i) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rcases List.mem_append.mp hq with h | h
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact Or.inl (hu k)
  rw [productGenerators,List.map_nil,List.nil_append] at h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  exact Or.inr rfl

theorem register_lift_eq_of_hom (hu : ∀ k, F.lift i k = u k) (k : F.kernel) :
    F.register.lift i k = F.lift i k := by
  have hg : (u k,k) ∈ listGroup (F.lookup i) := by
    rw [F.lookup_eq,mem_equalPairs]
    exact (hu k) ▸ F.value i k
  exact (Paired.lift_eq_of_split _ _ _ _ F.heightDomain.covers F.heightDomain.covers
    F.heightDomain.faithful F.heightDomain.faithful (F.lookup_split i u hu) k hg).trans (hu k).symm

end Frame

theorem whole_register_lift (j : Internal d) (i : Fin (whole j).m) (k : (whole j).kernel) :
    (whole j).register.lift i k = k :=
  (whole j).register_lift_eq_of_hom i (MonoidHom.id _) (fun _ => rfl) k

theorem whole_tabulated (j : Internal d) : (whole j).Tabulated :=
  ⟨(whole j).register,fun i k => (whole_register_lift j i k).symm⟩

end GI.Faithful.Ordinary
