module

public import GITheory.Group.Height.Outer.Geck.Triangular.Jacobi

@[expose] public section

/-!
# A triangular spanning theorem for generators in three families

The linear span of the diagonal generators and the two one-sided Lie
spans generate the entire Lie algebra as a vector space. In the
one-sided summands we may use only right-nested words.
-/

namespace GI.Geck.Bruhat

open LieSubalgebra
variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem triangular_span (D X Y : I → L)
    (hdd : ∀ i j, ⁅D i,D j⁆ = 0)
    (hdx : ∀ i j, ⁅D i,X j⁆ ∈ lieSpan R L (Set.range X))
    (hdy : ∀ i j, ⁅D i,Y j⁆ ∈ lieSpan R L (Set.range Y))
    (hxy : ∀ i j, ⁅X i,Y j⁆ ∈ Submodule.span R (Set.range D)) :
    (lieSpan R L (Set.range D ∪ Set.range X ∪ Set.range Y)).toSubmodule =
      Submodule.span R (Set.range D) ⊔ Submodule.span R {x | ∃ w i, nested X w i = x} ⊔
        Submodule.span R {x | ∃ w i, nested Y w i = x} := by
  rw [← span_nested,← span_nested]
  let C := Submodule.span R (Set.range D)
  let P := lieSpan R L (Set.range X)
  let N := lieSpan R L (Set.range Y)
  let V := C ⊔ P.toSubmodule ⊔ N.toSubmodule
  have hc : C ≤ V := le_sup_left.trans le_sup_left
  have hp : P.toSubmodule ≤ V := le_sup_right.trans le_sup_left
  have hn : N.toSubmodule ≤ V := le_sup_right
  have hx (i : I) : X i ∈ P := subset_lieSpan (Set.mem_range_self i)
  have hy (i : I) : Y i ∈ N := subset_lieSpan (Set.mem_range_self i)
  have hd (i : I) : D i ∈ C := Submodule.subset_span (Set.mem_range_self i)
  refine le_antisymm (lieSpan_le_of_stable ?_ ?_) ?_
  · rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
    · exact hc (hd i)
    · exact hp (hx i)
    · exact hn (hy i)
  · intro a ha u hu
    obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨d,hd',y,hy',rfl⟩ := Submodule.mem_sup.mp hv
    rw [lie_add,lie_add]
    refine V.add_mem (V.add_mem ?_ ?_) ?_
    · refine bracket_span ?_ hd'
      rintro _ ⟨i,rfl⟩
      rcases ha with (⟨j,rfl⟩|⟨j,rfl⟩)|⟨j,rfl⟩
      · rw [hdd]; exact V.zero_mem
      · rw [← lie_skew]; exact V.neg_mem (hp (hdx i j))
      · rw [← lie_skew]; exact V.neg_mem (hn (hdy i j))
    · rcases ha with (⟨j,rfl⟩|⟨j,rfl⟩)|⟨j,rfl⟩
      · exact hp (bracket_preserves (hdx j) hy')
      · exact hp (P.lie_mem (hx j) hy')
      · have hm (i : I) : ⁅Y j,X i⁆ ∈ C := by
          rw [← lie_skew]
          exact C.neg_mem (hxy i j)
        exact (sup_le hc hp) (mixed_bracket hdx hm hy')
    · rcases ha with (⟨j,rfl⟩|⟨j,rfl⟩)|⟨j,rfl⟩
      · exact hn (bracket_preserves (hdy j) hz)
      · exact (sup_le hc hn) (mixed_bracket hdy (hxy j) hz)
      · exact hn (N.lie_mem (hy j) hz)
  · refine sup_le (sup_le (Submodule.span_le.mpr ?_) ?_) ?_
    · exact fun _ hx => subset_lieSpan (Or.inl (Or.inl hx))
    · exact lieSpan_mono (fun _ hx => Or.inl (Or.inr hx))
    · exact lieSpan_mono (fun _ hx => Or.inr hx)

end GI.Geck.Bruhat
