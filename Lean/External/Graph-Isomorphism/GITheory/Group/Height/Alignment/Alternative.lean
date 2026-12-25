module

public import GITheory.Group.Height.Alignment.Collision
public import GITheory.Group.Height.Alignment.Independent

@[expose] public section

/-!
# The alternating row alternative

A proper projection need not reduce the price. If its potential has
not dropped by 1/32, the last residual is the independent product of
large supported alternating groups. The statement also covers a
transitive restriction over a smaller set of positions.
-/

namespace GI.Height.Alignment

open Function Subgroup

variable {P T I H : Type} [Group P] [Finite P] [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] [Finite I] [Group H] [Finite H]
    {F A : Subgroup P} [F.Normal] {t j : ℕ} {p : I → F →* T}

omit [Finite I] in
theorem row_bound (r : Proper.Row p) (hu : At j (P ⧸ F)) (hp : ∀ i, Paid (j+1) (p i)) :
    At (j+1) P := by
  apply Witness.at_succ (F := F)
  apply Detected.witness _ hu
  intro x _ hx
  obtain ⟨i,hi⟩ : ∃ i, p i x ≠ 1 := by
    by_contra! he
    exact hx (r.separate x he)
  exact ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,p i,r.onto i,hp i,hi⟩

theorem alternative (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) (e : T ≃* alternatingGroup (Fin t))
    (r : Proper.Row p) (ha : Transitive A p) (hc : centralizer (F : Set P) = ⊥)
    (hu : At j (P ⧸ F)) (hp : ∀ i, Paid (j+1) (p i))
    (hn : Nontrivial A) (hj : j+1 ≤ height H) (hm : mass P ≤ mass H) :
    potential A + 1/32 ≤ potential H ∨
      ∃ (hw : residual j A ≤ F.comap A.subtype) (s : ℕ) (u : I → Finset (Fin t)),
        Independent p e hw s u := by
  by_cases h : At j A
  · have hl := potential.unit hn ((height.le_iff.mpr h).trans_lt hj) ((mass.mono A).trans hm)
    left
    linarith
  have hw : residual j A ≤ F.comap A.subtype :=
    (residual.preserved_of_estimates main estimates A.subtype j).trans
      (comap_mono (residual.le hu))
  obtain ⟨s,u,b⟩ := supports main estimates ht hII e r ha hp hw h
  have hb := At.subgroup_of_estimates main estimates (row_bound r hu hp) A
  have ht' := Alternating.large ht hII
  have hs := r.alt_size hc ⟨t,by omega,⟨e⟩⟩
  rw [Alternating.mass_eq ht e] at hs
  by_cases hd : Injective fun i => (reading p hw i).ker
  · exact Or.inr ⟨hw,s,u,b,b.row r ha hd,hb,h,(mass.mono A).trans hs⟩
  have hl := b.linked_mass r ha hd
  rw [Alternating.mass_eq ht e] at hl
  exact Or.inl (linked b.survives.toNear ht hII hn ((height.le_iff.mpr hb).trans hj)
    hs hm hl)

theorem supplement (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : 5 ≤ letters T) (hII : ¬ TypeI T)
    (r : Proper.Row p) (ha : A ⊔ F = ⊤) (hc : centralizer (F : Set P) = ⊥)
    (hu : At j (P ⧸ F)) (hp : ∀ i, Paid (j+1) (p i))
    (hn : Nontrivial A) (hj : j+1 ≤ height H) (hm : mass P ≤ mass H) :
    potential A + 1/32 ≤ potential H ∨
      ∃ (e : T ≃* alternatingGroup (Fin (letters T))) (hw : residual j A ≤ F.comap A.subtype)
        (s : ℕ) (u : I → Finset (Fin (letters T))), Independent p e hw s u := by
  obtain ⟨_,⟨e⟩⟩ := letters_mem ht
  exact (alternative main estimates ht (mt (typeI_alt ht e).mpr hII) e r (r.supplement ha)
    hc hu hp hn hj hm).imp_right fun h => ⟨e,h⟩

end GI.Height.Alignment
