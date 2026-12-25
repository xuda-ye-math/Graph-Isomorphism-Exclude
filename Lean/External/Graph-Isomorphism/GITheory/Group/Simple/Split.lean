module

public import GITheory.Group.Simple.Diagonal

@[expose] public section

/-!
# Splitting off full simple projections

After splitting the coordinates into two families, the joint image
is the direct product of the two images whenever the second kernel
surjects onto every full simple coordinate. This applies to proper
projections of the same simple type and to arbitrary solvable images.
-/

namespace GI.Simple

variable {G H T : Type*} [Group G] [Group H] [Group T]
  {ι κ : Type*} {A : ι → Type*} [∀ i, Group (A i)]

theorem map_ker_of_smaller [IsSimpleGroup T] (p : G →* T) (hp : Function.Surjective p)
    (q : G →* H) [Finite q.range] (hlt : Nat.card q.range < Nat.card T) :
    q.ker.map p = ⊤ := by
  apply map_ker_eq_top p hp q
  intro hk
  obtain ⟨u, hu, _⟩ := descend_range q p hp hk
  exact hlt.not_ge (Nat.card_le_card_of_surjective _ hu)

theorem map_ker_of_proper [IsSimpleGroup T] [Finite T] (p : G →* T)
    (hp : Function.Surjective p) (q : G →* T) (hq : ¬ Function.Surjective q) :
    q.ker.map p = ⊤ := by
  apply map_ker_of_smaller p hp q
  have h := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr (mt MonoidHom.range_eq_top.mp hq))
  rwa [Subgroup.card_top] at h

theorem map_ker_of_solvable [IsSimpleGroup T] [Group.IsPerfect T] (p : G →* T)
    (hp : Function.Surjective p) (q : G →* H) [Group.IsSolvable q.range] :
    q.ker.map p = ⊤ := by
  apply map_ker_eq_top p hp q
  intro hk
  obtain ⟨u, hu, _⟩ := descend_range q p hp hk
  exact Group.IsPerfect.not_isSolvable T (Group.isSolvable_of_surjective hu)

theorem ker_pi (p : ∀ i, G →* A i) :
    (MonoidHom.pi p).ker = ⨅ i ∈ (Set.univ : Set ι), (p i).ker := by
  ext x
  simp [Subgroup.mem_iInf, MonoidHom.mem_ker, funext_iff]

theorem map_ker_pi_of_proper [IsSimpleGroup T] [Group.IsPerfect T] [Finite T] [Finite κ]
    (p : G →* T) (hp : Function.Surjective p) (q : κ → G →* T)
    (hq : ∀ j, ¬ Function.Surjective (q j)) :
    (MonoidHom.pi q).ker.map p = ⊤ := by
  rw [ker_pi]
  exact normal_images p hp _ _ (Set.finite_univ) (fun j _ => (q j).normal_ker)
    (fun j _ => map_ker_of_proper p hp _ (hq j))

theorem split [Finite ι] [∀ i, IsSimpleGroup (A i)] [∀ i, Group.IsPerfect (A i)]
    (p : ∀ i, G →* A i) (hp : ∀ i, Function.Surjective (p i)) (q : G →* H)
    (hq : ∀ i, q.ker.map (p i) = ⊤)
    (hsep : ∀ x, (∀ i, p i x = 1) → q x = 1 → x = 1) :
    ∃ e : G ≃* ((MonoidHom.pi p).range × q.range),
      ∀ x, e x = ((MonoidHom.pi p).rangeRestrict x, q.rangeRestrict x) := by
  let f := (MonoidHom.pi p).rangeRestrict.prod q.rangeRestrict
  have hinj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    unfold f
    rw [MonoidHom.ker_prod, MonoidHom.ker_rangeRestrict, MonoidHom.ker_rangeRestrict]
    apply bot_unique
    intro x hx
    have hx' : MonoidHom.pi p x = 1 := hx.1
    exact Subgroup.mem_bot.mpr (hsep x (fun i => congrFun hx' i) hx.2)
  have hsurj : Function.Surjective f := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := (MonoidHom.pi p).rangeRestrict_surjective a
    obtain ⟨y, rfl⟩ := q.rangeRestrict_surjective b
    obtain ⟨z, hz, hzp⟩ := lift_diagonal p Set.univ Set.finite_univ
      (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun i _ => hp i)
      q.ker (fun i _ => hq i) _ (OnDiagonals.of_element p _ (x * y⁻¹))
    refine ⟨z * y, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · funext i
      change p i (z * y) = p i x
      rw [map_mul, hzp i (Set.mem_univ _), map_mul, map_inv, inv_mul_cancel_right]
    · change q (z * y) = q y
      rw [map_mul, MonoidHom.mem_ker.mp hz, one_mul]
  exact ⟨MulEquiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩

/-- Full projections split from proper projections of the same finite type. -/
theorem split_proper [IsSimpleGroup T] [Group.IsPerfect T] [Finite T] [Finite ι] [Finite κ]
    (p : ι → G →* T) (hp : ∀ i, Function.Surjective (p i))
    (q : κ → G →* T) (hq : ∀ j, ¬ Function.Surjective (q j))
    (hsep : ∀ x, (∀ i, p i x = 1) → (∀ j, q j x = 1) → x = 1) :
    ∃ e : G ≃* ((MonoidHom.pi p).range × (MonoidHom.pi q).range),
      ∀ x, e x = ((MonoidHom.pi p).rangeRestrict x, (MonoidHom.pi q).rangeRestrict x) :=
  split p hp (MonoidHom.pi q) (fun i => map_ker_pi_of_proper _ (hp i) q hq)
    (fun x hx hy => hsep x hx (fun j => congrFun hy j))

/-- This includes every abelian extra projection. -/
theorem split_solvable [Finite ι] [∀ i, IsSimpleGroup (A i)] [∀ i, Group.IsPerfect (A i)]
    (p : ∀ i, G →* A i) (hp : ∀ i, Function.Surjective (p i)) (q : G →* H)
    [Group.IsSolvable q.range] (hsep : ∀ x, (∀ i, p i x = 1) → q x = 1 → x = 1) :
    ∃ e : G ≃* ((MonoidHom.pi p).range × q.range),
      ∀ x, e x = ((MonoidHom.pi p).rangeRestrict x, q.rangeRestrict x) :=
  split p hp q (fun i => map_ker_of_solvable _ (hp i) q) hsep

end GI.Simple
