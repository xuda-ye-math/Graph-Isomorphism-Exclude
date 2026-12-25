module

public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# Diagonals in subdirect products

Full simple projections with the same kernel differ by an isomorphism.
A tuple in the ambient product lifts exactly when it respects all such
identifications. The same lifting theorem works inside any normal
subgroup that maps onto each full coordinate.
-/

namespace GI.Simple

variable {G H T : Type*} [Group G] [Group H] [Group T]

theorem injective_of_surjective [IsSimpleGroup H] [Nontrivial T]
    (u : H →* T) (hu : Function.Surjective u) : Function.Injective u := by
  apply (MonoidHom.ker_eq_bot_iff u).mp
  refine u.normal_ker.eq_bot_or_eq_top.resolve_right ?_
  intro h
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  obtain ⟨x, rfl⟩ := hu t
  exact ht (MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top x))

theorem equiv_of_kernel_le [IsSimpleGroup H] [Nontrivial T]
    (q : G →* H) (hq : Function.Surjective q) (p : G →* T) (hp : Function.Surjective p)
    (hk : q.ker ≤ p.ker) : ∃ e : H ≃* T, ∀ x, e (q x) = p x := by
  obtain ⟨u, hu⟩ := descend q hq p hk
  have hs : Function.Surjective u := by
    intro y
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨q x, hu x⟩
  exact ⟨MulEquiv.ofBijective u ⟨injective_of_surjective u hs, hs⟩, hu⟩

theorem kernel_le_iff_eq [IsSimpleGroup H] [Nontrivial T]
    (q : G →* H) (hq : Function.Surjective q) (p : G →* T) (hp : Function.Surjective p) :
    q.ker ≤ p.ker ↔ q.ker = p.ker := by
  refine ⟨fun hk => le_antisymm hk ?_, Eq.le⟩
  obtain ⟨e, he⟩ := equiv_of_kernel_le q hq p hp hk
  intro x hx
  exact e.injective ((he x).trans ((MonoidHom.mem_ker.mp hx).trans (map_one e).symm))

variable {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]

/-- A tuple lies on all diagonals determined by the projections. -/
def OnDiagonals (p : ∀ i, G →* A i) (s : Set ι) (z : ∀ i, A i) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ e : A i ≃* A j, (∀ x, e (p i x) = p j x) → e (z i) = z j

theorem OnDiagonals.of_element (p : ∀ i, G →* A i) (s : Set ι) (x : G) :
    OnDiagonals p s (fun i => p i x) :=
  fun _ _ _ _ _ he => he x

/-- Correct a tuple at a single new index while preserving every
previously fixed coordinate. -/
theorem lift_diagonal (p : ∀ i, G →* A i) (s : Set ι) (hs : s.Finite)
    (ht : ∀ i ∈ s, IsSimpleGroup (A i)) (hf : ∀ i ∈ s, Group.IsPerfect (A i))
    (hp : ∀ i ∈ s, Function.Surjective (p i)) (N : Subgroup G) [N.Normal]
    (hn : ∀ i ∈ s, N.map (p i) = ⊤) (z : ∀ i, A i) (hz : OnDiagonals p s z) :
    ∃ x ∈ N, ∀ i ∈ s, p i x = z i := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, N.one_mem, fun _ hi => False.elim hi⟩
  | @insert i s _ hs ih =>
    have hsub : s ⊆ insert i s := Set.subset_insert i s
    have hi := Set.mem_insert i s
    have hi' := ht i hi
    have hi'' := hf i hi
    obtain ⟨x, hx, he⟩ := ih (fun j hj => ht j (hsub hj)) (fun j hj => hf j (hsub hj))
      (fun j hj => hp j (hsub hj)) (fun j hj => hn j (hsub hj))
      (fun j hj k hk => hz j (hsub hj) k (hsub hk))
    by_cases h : ∃ j ∈ s, (p j).ker ≤ (p i).ker
    · obtain ⟨j, hj, hk⟩ := h
      have hj' := ht j (hsub hj)
      obtain ⟨e, hm⟩ := equiv_of_kernel_le (p j) (hp j (hsub hj)) (p i) (hp i hi) hk
      refine ⟨x, hx, ?_⟩
      intro k hks
      rcases hks with rfl | hks
      · rw [← hm x, he j hj, hz j (hsub hj) _ hi e hm]
      · exact he k hks
    · push Not at h
      let K := ⨅ j ∈ s, (p j).ker
      have hK : K.Normal := Subgroup.normal_iInf_normal
        (fun j => Subgroup.normal_iInf_normal (fun _ => (p j).normal_ker))
      have htop : K.map (p i) = ⊤ :=
        normal_images (p i) (hp i hi) (fun j => (p j).ker) s hs
          (fun j _ => (p j).normal_ker) (fun j hj => map_ker_eq_top _ (hp i hi) _ (h j hj))
      have hall := map_inf (p i) N K (hn i hi) htop
      have hm : (p i x)⁻¹ * z i ∈ (N ⊓ K).map (p i) := hall.symm ▸ Subgroup.mem_top _
      obtain ⟨y, hy, hyi⟩ := Subgroup.mem_map.mp hm
      refine ⟨x * y, N.mul_mem hx hy.1, ?_⟩
      intro j hjs
      rw [map_mul]
      rcases hjs with rfl | hjs
      · rw [hyi, mul_inv_cancel_left]
      · have hyj : p j y = 1 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy.2 j) hjs
        rw [hyj, mul_one, he j hjs]

theorem diagonal_iff (p : ∀ i, G →* A i) (s : Set ι) (hs : s.Finite)
    (ht : ∀ i ∈ s, IsSimpleGroup (A i)) (hf : ∀ i ∈ s, Group.IsPerfect (A i))
    (hp : ∀ i ∈ s, Function.Surjective (p i)) (z : ∀ i, A i) :
    (∃ x, ∀ i ∈ s, p i x = z i) ↔ OnDiagonals p s z := by
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨x, hx⟩ i hi j hj e he
    rw [← hx i hi, ← hx j hj, he]
  · obtain ⟨x, _, hx⟩ := lift_diagonal p s hs ht hf hp ⊤
      (fun i hi => Subgroup.map_top_of_surjective (p i) (hp i hi)) z hz
    exact ⟨x, hx⟩

/-- Independently prescribe the values of a finite family of full
projections with pairwise distinct kernels. -/
theorem independent (p : ∀ i, G →* A i) (s : Set ι) (hs : s.Finite)
    (ht : ∀ i ∈ s, IsSimpleGroup (A i)) (hf : ∀ i ∈ s, Group.IsPerfect (A i))
    (hp : ∀ i ∈ s, Function.Surjective (p i)) (hd : s.InjOn (fun i => (p i).ker))
    (z : ∀ i, A i) : ∃ x, ∀ i ∈ s, p i x = z i := by
  apply (diagonal_iff p s hs ht hf hp z).mpr
  intro i hi j hj e he
  have hker : (p i).ker = (p j).ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← he, map_eq_one_iff e e.injective]
  obtain rfl := hd hi hj hker
  obtain ⟨x, hx⟩ := hp i hi (z i)
  rw [← hx, he]

end GI.Simple
