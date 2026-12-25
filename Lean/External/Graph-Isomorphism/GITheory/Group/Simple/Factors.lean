module

public import GITheory.Group.Simple.Transitive

@[expose] public section

/-!
# Normal subgroups of powers of a nonabelian simple group

The subgroup supported at one index has a full image there. If a
normal subgroup has nontrivial projection at that index, their
intersection still maps onto the whole factor, so it contains the
entire coordinate subgroup.
-/

namespace GI.Simple

variable {ι T : Type*} [Group T]

def supported (s : Set ι) : Subgroup (ι → T) where
  carrier := {g | ∀ i, i ∉ s → g i = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' {x y} hx hy := fun i hi => by rw [Pi.mul_apply, hx i hi, hy i hi, mul_one]
  inv_mem' {x} hx := fun i hi => by rw [Pi.inv_apply, hx i hi, inv_one]

@[simp] theorem mem_supported {s : Set ι} {g : ι → T} :
    g ∈ supported s ↔ ∀ i, i ∉ s → g i = 1 := Iff.rfl

instance supported_normal (s : Set ι) : (supported (T := T) s).Normal where
  conj_mem g hg a i hi := by simp [mem_supported.mp hg i hi]

abbrev factor (T : Type*) [Group T] (i : ι) := supported (T := T) ({i} : Set ι)

theorem mem_factor {i : ι} {g : ι → T} : g ∈ factor T i ↔ ∀ j, j ≠ i → g j = 1 := Iff.rfl

theorem factor_value (i : ι) (t : T) : ∃ g ∈ factor T i, g i = t := by
  classical
  exact ⟨Function.update (1 : ι → T) i t, fun _ hj => Function.update_of_ne hj _ _,
    Function.update_self _ _ _⟩

theorem factor_ext {i : ι} {g h : ι → T} (hg : g ∈ factor T i) (hh : h ∈ factor T i)
    (he : g i = h i) : g = h := by
  funext j
  by_cases hji : j = i
  · exact hji.symm ▸ he
  · exact (mem_factor.mp hg j hji).trans (mem_factor.mp hh j hji).symm

theorem supported_le (D : Subgroup (ι → T)) (s : Set ι) (hs : s.Finite)
    (h : ∀ i ∈ s, factor T i ≤ D) : supported s ≤ D := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro x hx
    have he : x = 1 := funext (fun i => mem_supported.mp hx i (Set.notMem_empty i))
    exact he.symm ▸ D.one_mem
  | @insert i s _ _ ih =>
    intro x hx
    obtain ⟨g, hg, he⟩ := factor_value i (x i)
    have hu : x * g⁻¹ ∈ supported s := by
      intro j hj
      by_cases hji : j = i
      · subst j; simp [he]
      · have hj' : j ∉ insert i s := fun h' => h'.elim hji hj
        simp [mem_supported.mp hx j hj', mem_factor.mp hg j hji]
    have h1 := ih (fun j hj => h j (Set.mem_insert_of_mem i hj)) hu
    exact (D.mul_mem_cancel_right (D.inv_mem (h i (Set.mem_insert i s) hg))).mp h1

theorem factor_ne_bot [Nontrivial T] (i : ι) : factor T i ≠ ⊥ := by
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  obtain ⟨g, hg, he⟩ := factor_value i t
  intro h
  rw [h, Subgroup.mem_bot] at hg
  exact ht (he.symm.trans (congrFun hg i))

theorem factor_le_iff [Nontrivial T] (i j : ι) : factor T i ≤ factor T j ↔ i = j := by
  refine ⟨?_, fun he => he ▸ le_rfl⟩
  intro h
  by_contra hne
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  obtain ⟨g, hg, he⟩ := factor_value i t
  exact ht (he.symm.trans (mem_factor.mp (h hg) i hne))

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem center_bot : Subgroup.center T = ⊥ := by
  have hn : (Subgroup.center T).Normal := inferInstance
  exact hn.eq_bot_or_eq_top.resolve_right fun h =>
    top_ne_bot (Group.IsPerfect.commutator_eq_top.symm.trans
      ((commutator_eq_bot_iff_center_eq_top T).mpr h))

theorem factor_centralizer (i : ι) (g : ι → T) :
    g ∈ Subgroup.centralizer (factor T i : Set (ι → T)) ↔ g i = 1 := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    have hc : g i ∈ Subgroup.center T := by
      apply Subgroup.mem_center_iff.mpr
      intro t
      obtain ⟨x, hx, rfl⟩ := factor_value i t
      exact congrFun (h x hx) i
    rwa [center_bot, Subgroup.mem_bot] at hc
  · intro h x hx
    funext j
    by_cases hj : j = i
    · subst j; simp [h]
    · simp [mem_factor.mp hx j hj]

theorem factor_le_of_nontrivial (D : Subgroup (ι → T)) [hn : D.Normal]
    {g : ι → T} (hg : g ∈ D) {i : ι} (hi : g i ≠ 1) : factor T i ≤ D := by
  let p := Pi.evalMonoidHom (fun _ : ι => T) i
  have hp : Function.Surjective p := fun t => ⟨fun _ => t, rfl⟩
  have hd : D.map p = ⊤ := by
    apply (hn.map p hp).eq_bot_or_eq_top.resolve_left
    intro h
    exact hi ((Subgroup.map_eq_bot_iff _).mp h hg)
  have hf : (factor T i).map p = ⊤ := by
    apply top_unique
    intro t _
    exact factor_value i t
  have htop := map_inf p D (factor T i) hd hf
  intro x hx
  have hx' : x i ∈ (D ⊓ factor T i).map p := htop.symm ▸ Subgroup.mem_top _
  obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx'
  exact factor_ext hy.2 hx he ▸ hy.1

theorem normal_product [Finite ι] (D : Subgroup (ι → T)) [D.Normal] :
    D = supported {i | factor T i ≤ D} := by
  refine le_antisymm ?_ (supported_le D _ (Set.toFinite _) (fun _ h => h))
  intro g hg i hi
  exact by_contra fun h => hi (factor_le_of_nontrivial D hg h)

end GI.Simple
