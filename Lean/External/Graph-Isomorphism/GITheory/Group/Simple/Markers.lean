module

public import GITheory.Group.Simple.Conjugation

@[expose] public section

/-!
# One point per factor index

At a proper projection choose a translate outside the projection.
At a full projection choose a nonidentity translate and one partner
with the same kernel. The resulting point can be reached from the
basepoint only in its own factor or in that partner. Consequently a
normalizing permutation fixing all the chosen points induces a
permutation of the factors whose square is the identity.
-/

namespace GI.Simple

variable {ι S X : Type*} [Group S] (ρ : RightAction (ι → S) X) (x : X)

theorem equal_translates {a b : ι → S} (h : ρ.act x a = ρ.act x b) :
    a * b⁻¹ ∈ ρ.stabilizer x := by
  rw [ρ.mem_stabilizer, ρ.act_mul, h, ρ.act_inv]

def Marker (i : ι) (y : X) : Prop :=
  (∃ a ∈ factor S i, ρ.act x a = y) ∧
  ∃ j, ∀ k, ∀ b ∈ factor S k, ρ.act x b = y → k = i ∨ k = j

theorem marker_proper (i : ι)
    (hi : ¬ Function.Surjective (projection (ρ.stabilizer x) i)) :
    ∃ y, Marker ρ x i y := by
  unfold Function.Surjective at hi
  push Not at hi
  obtain ⟨t, ht⟩ := hi
  obtain ⟨a, ha, hai⟩ := factor_value i t
  refine ⟨ρ.act x a, ⟨a, ha, rfl⟩, i, ?_⟩
  intro k b hb he
  by_cases h : k = i
  · exact Or.inl h
  · apply False.elim
    apply ht ⟨_, equal_translates ρ x he.symm⟩
    simp [hai, mem_factor.mp hb i (Ne.symm h)]

theorem marker_partner [Nontrivial S] (i j : ι) (hne : j ≠ i)
    (hk : (projection (ρ.stabilizer x) j).ker = (projection (ρ.stabilizer x) i).ker) :
    ∃ y, Marker ρ x i y := by
  obtain ⟨t, ht⟩ := exists_ne (1 : S)
  obtain ⟨a, ha, hai⟩ := factor_value i t
  refine ⟨ρ.act x a, ⟨a, ha, rfl⟩, j, ?_⟩
  intro k b hb he
  by_contra! h
  let g : ρ.stabilizer x := ⟨_, equal_translates ρ x he.symm⟩
  have hj : g ∈ (projection (ρ.stabilizer x) j).ker := by
    rw [MonoidHom.mem_ker]
    simp [g, mem_factor.mp ha j hne, mem_factor.mp hb j (Ne.symm h.2)]
  rw [hk, MonoidHom.mem_ker] at hj
  exact ht (by simpa [g, hai, mem_factor.mp hb i (Ne.symm h.1)] using hj)

variable [IsSimpleGroup S] [Group.IsPerfect S]

theorem exists_marker [Finite ι] [Finite S] (ht : ρ.Transitive)
    (hf : Function.Injective ρ.toPerm) (i : ι) : ∃ y, Marker ρ x i y := by
  by_cases hi : Function.Surjective (projection (ρ.stabilizer x) i)
  · let _ := Fintype.ofFinite ι
    obtain ⟨j, _, hne, hk⟩ :=
      stabilizer_partners ρ ht hf x i (Finset.mem_univ _) hi
    exact marker_partner ρ x i j hne hk
  · exact marker_proper ρ x i hi

theorem fixed_marker_square (w : Equiv.Perm X) (e : MulAut (ι → S))
    (hw : Intertwines ρ w e) (hx : w x = x) {i : ι} {y : X}
    (hm : Marker ρ x i y) (hy : w y = y) :
    factorPerm e (factorPerm e i) = i := by
  obtain ⟨⟨a, ha, he⟩, j, hj⟩ := hm
  have hstep (b : ι → S) (hb : ρ.act x b = y) : ρ.act x (e b) = y := by
    rw [← hx, ← hw, hb, hy]
  have h1 := (moves_factorPerm e i a).mp ha
  have h2 := (moves_factorPerm e _ (e a)).mp h1
  rcases hj _ _ h1 (hstep a he) with h | h
  · rw [h, h]
  rcases hj _ _ h2 (hstep _ (hstep a he)) with h' | h'
  · exact h'
  · have hi := (factorPerm e).injective (h'.trans h.symm)
    rw [hi, hi]

theorem fixed_markers (w : Equiv.Perm X) (e : MulAut (ι → S))
    (hw : Intertwines ρ w e) (hx : w x = x) (y : ι → X)
    (hm : ∀ i, Marker ρ x i (y i)) (hy : ∀ i, w (y i) = y i) :
    factorPerm e * factorPerm e = 1 := by
  ext i
  exact fixed_marker_square ρ x w e hw hx (hm i) (hy i)

end GI.Simple
