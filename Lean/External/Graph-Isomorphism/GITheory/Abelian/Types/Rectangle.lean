module

public import GITheory.Table.Closure

@[expose] public section

/-!
# A column can be recovered from one row

Choose a successful entry in a fixed row. Any other row which can
participate in a full match must have a successful entry outside the
chosen column. That entry and the fixed row determine the missing cell.
-/

namespace GI.Abelian.Types.Sparse

variable {G I : Type*} [Group G] {T : Table G I} (h : Rectangle T)
    {a b i j : I} {u v : G}

include h in
theorem shift (hu : u ∈ T a b) (hv : v ∈ T a j) :
    (fun g => g * (v⁻¹*u)) '' T i j = T i b := by
  ext g
  constructor
  · rintro ⟨k,hk,rfl⟩
    dsimp only
    rw [← mul_assoc]
    exact h hk hv hu
  · intro hg
    refine ⟨g*u⁻¹*v,h hg hu hv,?_⟩
    dsimp only
    rw [← mul_assoc,mul_inv_cancel_right,inv_mul_cancel_right]

include h in
theorem empty (hu : u ∈ T a b) (hi : (T i j).Nonempty) (ha : T a j = ∅) :
    T i b = ∅ := by
  obtain ⟨x,hx⟩ := hi
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ hg =>
    Set.notMem_empty _ (ha.le (h hu hg hx))

include h in
theorem other_column (hu : u ∈ T a b) (hi : i ≠ a)
    {σ : I → I} (hs : Function.Injective σ) (hf : ∀ k, (T k (σ k)).Nonempty) :
    ∃ j, j ≠ b ∧ (T i j).Nonempty := by
  by_cases he : σ i = b
  · obtain ⟨x,hx⟩ := hf i
    obtain ⟨y,hy⟩ := hf a
    rw [he] at hx
    exact ⟨σ a,fun h' => hi (hs (he.trans h'.symm)),_,h hx hu hy⟩
  · exact ⟨σ i,he,hf i⟩

include h in
theorem excludes (hu : u ∈ T a b) (hi : i ≠ a) (hem : ∀ j, j ≠ b → T i j = ∅)
    {Q : Type*} [Group Q] (π : G →* Q) (r : RightAction Q I) :
    Matches r (fun k l => π '' T k l) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hf (k : I) : (T k (r.actEquiv q k)).Nonempty := by
    obtain ⟨_,hg,_⟩ := hq k
    exact ⟨_,hg⟩
  obtain ⟨j,hj,x,hx⟩ := other_column h hu hi (r.actEquiv q).injective hf
  exact Set.notMem_empty _ ((hem j hj).le hx)

end GI.Abelian.Types.Sparse
