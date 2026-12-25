module

public import GITheory.Group.Composition
public import Mathlib.GroupTheory.IsPerfect

@[expose] public section

/-!
# Perfect images and coordinate factorizations

The intersection argument applies to arbitrary finite families of
normal subgroups. A group given by jointly faithful projections can
therefore map onto a nonabelian simple group only through a single
coordinate. The factorization is through that coordinate's image,
even if the projection is not onto the entire coordinate group.
-/

namespace GI.Simple

variable {G H T : Type*} [Group G] [Group H] [Group T]

theorem perfect_of_nonabelian [IsSimpleGroup T] (hna : ¬ IsMulCommutative T) :
    Group.IsPerfect T := by
  have hn : (commutator T).Normal := inferInstance
  exact ⟨hn.eq_bot_or_eq_top.resolve_left (mt (commutator_eq_bot_iff T).mp hna)⟩

theorem map_inf [Group.IsPerfect T] (p : G →* T) (A B : Subgroup G) [A.Normal] [B.Normal]
    (ha : A.map p = ⊤) (hb : B.map p = ⊤) : (A ⊓ B).map p = ⊤ := by
  have h := Subgroup.map_mono (f := p) (Subgroup.commutator_le_inf A B)
  rw [Subgroup.map_commutator, ha, hb, ← commutator_def, Group.IsPerfect.commutator_eq_top] at h
  exact top_unique h

variable {ι : Type*}

theorem normal_images [Group.IsPerfect T] (p : G →* T) (hp : Function.Surjective p)
    (K : ι → Subgroup G) (s : Set ι) (hs : s.Finite)
    (hn : ∀ i ∈ s, (K i).Normal) (hm : ∀ i ∈ s, (K i).map p = ⊤) :
    (⨅ i ∈ s, K i).map p = ⊤ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using Subgroup.map_top_of_surjective p hp
  | @insert i s _ _ ih =>
    have hn' (j) (hj : j ∈ s) := hn j (Set.mem_insert_of_mem _ hj)
    have hm' (j) (hj : j ∈ s) := hm j (Set.mem_insert_of_mem _ hj)
    have h1 := hn i (Set.mem_insert i s)
    have h2 : (⨅ j ∈ s, K j).Normal :=
      Subgroup.normal_iInf_normal (fun j => Subgroup.normal_iInf_normal (hn' j))
    rw [iInf_insert]
    exact map_inf p _ _ (hm _ (Set.mem_insert i s)) (ih hn' hm')

/-- Descend a homomorphism along a surjection when it kills its kernel. -/
theorem descend (q : G →* H) (hq : Function.Surjective q) (p : G →* T)
    (hk : q.ker ≤ p.ker) : ∃ u : H →* T, ∀ x, u (q x) = p x := by
  let f : {f : G →* T // q.ker ≤ f.ker} := ⟨p, hk⟩
  exact ⟨q.liftOfSurjective hq f, q.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv hq) f⟩

theorem descend_range (q : G →* H) (p : G →* T) (hp : Function.Surjective p)
    (hk : q.ker ≤ p.ker) :
    ∃ u : q.range →* T, Function.Surjective u ∧ ∀ x, u (q.rangeRestrict x) = p x := by
  obtain ⟨u, hu⟩ := descend q.rangeRestrict q.rangeRestrict_surjective p
    (by rw [q.ker_rangeRestrict]; exact hk)
  refine ⟨u, ?_, hu⟩
  intro t
  obtain ⟨x, rfl⟩ := hp t
  exact ⟨q.rangeRestrict x, hu x⟩

theorem map_ker_eq_top [IsSimpleGroup T] (p : G →* T) (hp : Function.Surjective p)
    (q : G →* H) (hne : ¬ q.ker ≤ p.ker) : q.ker.map p = ⊤ :=
  (q.normal_ker.map p hp).eq_bot_or_eq_top.resolve_left (mt (Subgroup.map_eq_bot_iff _).mp hne)

variable {A : ι → Type*} [∀ i, Group (A i)]

/-- One kernel must be killed whenever their intersection is killed.
The coordinate maps need not be jointly faithful. -/
theorem factors_kernel [IsSimpleGroup T] [Group.IsPerfect T] (p : G →* T)
    (hp : Function.Surjective p) (q : ∀ i, G →* A i) (s : Set ι) (hs : s.Finite)
    (hkill : (⨅ i ∈ s, (q i).ker) ≤ p.ker) : ∃ i ∈ s, (q i).ker ≤ p.ker := by
  by_contra! h
  have htop := normal_images p hp (fun i => (q i).ker) s hs (fun i _ => (q i).normal_ker)
    (fun i hi => map_ker_eq_top p hp (q i) (h i hi))
  have hbot := (Subgroup.map_eq_bot_iff _).mpr hkill
  exact top_ne_bot (htop.symm.trans hbot)

theorem factors_coordinate [IsSimpleGroup T] [Group.IsPerfect T] (p : G →* T)
    (hp : Function.Surjective p) (q : ∀ i, G →* A i) (s : Set ι) (hs : s.Finite)
    (hsep : ∀ x, (∀ i ∈ s, q i x = 1) → x = 1) :
    ∃ i ∈ s, ∃ u : (q i).range →* T, Function.Surjective u ∧
      ∀ x, u ((q i).rangeRestrict x) = p x := by
  have hkill : (⨅ i ∈ s, (q i).ker) ≤ p.ker := by
    intro x hx
    have he := hsep x (fun i hi => Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx i) hi)
    exact he.symm ▸ p.ker.one_mem
  obtain ⟨i, hi, hk⟩ := factors_kernel p hp q s hs hkill
  exact ⟨i, hi, descend_range (q i) p hp hk⟩

end GI.Simple
