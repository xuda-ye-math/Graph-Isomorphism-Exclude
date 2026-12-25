module

public import GITheory.Group.Height.Alignment.Children

@[expose] public section

/-!
# Choosing blocks from the original potential

Mark precisely the nontrivial rows that have not already paid the
first drop. This avoids making any choice of coordinates in defining
the subgroup, and makes the decision invariant under isomorphism.
-/

namespace GI.Height.Alignment

open Function Subgroup

def Marked (A : Type) [Group A] [Finite A] (Φ : ℝ) : Prop :=
  Nontrivial A ∧ Φ < potential A + 1/32

open scoped Classical in
noncomputable def cut (A : Type) [Group A] [Finite A] (j : ℕ) (Φ : ℝ) : Subgroup A :=
  if Marked A Φ then residual j A else ⊥

def Available (A : Type) [Group A] [Finite A] (j : ℕ) (Φ : ℝ) : Prop :=
  ∃ b : Block A, b.W = cut A j Φ ∧ b.Cost Φ

variable {A B : Type} [Group A] [Finite A] [Group B] [Finite B] {j : ℕ} {Φ : ℝ}

theorem marked_congr (e : A ≃* B) : Marked A Φ ↔ Marked B Φ := by
  rw [Marked,Marked,potential.congr e]
  exact and_congr_left' ⟨fun _ => e.injective.nontrivial,fun _ => e.symm.injective.nontrivial⟩

theorem cut_congr (e : A ≃* B) :
    (cut A j Φ).map e.toMonoidHom = cut B j Φ := by
  unfold cut
  by_cases h : Marked A Φ
  · rw [ite_eq_left h,ite_eq_left ((marked_congr e).mp h)]
    exact residual.map e.toMonoidHom e.surjective j
  rw [ite_eq_right h,ite_eq_right (mt (marked_congr e).mpr h),Subgroup.map_bot]

theorem available_low (h : ¬ Marked A Φ) : Available A j Φ := by
  refine ⟨Block.blank A,?_,Block.blank_cost (fun hn => le_of_not_gt fun hp => h ⟨hn,hp⟩)⟩
  rw [cut,ite_eq_right h]
  rfl

theorem marked_of_cut_ne (h : cut A j Φ ≠ ⊥) : Marked A Φ := by
  by_contra hn
  exact h (by rw [cut,ite_eq_right hn])

section Row

variable {P T I H : Type} [Group P] [Finite P] [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] [Finite I] [Group H] [Finite H] {F S : Subgroup P} [F.Normal]
    {t : ℕ} {p : I → F →* T}
    (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) (e : T ≃* alternatingGroup (Fin t))
    (r : Proper.Row p) (ha : Transitive S p) (hc : centralizer (F : Set P) = ⊥)
    (hu : At j (P ⧸ F)) (hp : ∀ i, Paid (j+1) (p i))
    (hj : j+1 ≤ height H) (hm : mass P ≤ mass H) (hΦ : potential H ≤ Φ)

include main estimates ht hII e r ha hc hu hp hj hm hΦ

theorem supported_cut (hn : cut S j Φ ≠ ⊥) :
    cut S j Φ = residual j S ∧
      ∃ (hw : residual j S ≤ F.comap S.subtype) (s : ℕ) (u : I → Finset (Fin t)),
        Independent p e hw s u := by
  have hh := marked_of_cut_ne hn
  exact ⟨by rw [cut,ite_eq_left hh],(alternative main estimates ht hII e r ha hc hu hp
    hh.1 hj hm).resolve_left (fun hl => hh.2.not_ge (hl.trans hΦ))⟩

theorem available : Available S j Φ := by
  by_cases hh : Marked S Φ
  · obtain ⟨_,_,_,b⟩ := (alternative main estimates ht hII e r ha hc hu hp
      hh.1 hj hm).resolve_left (fun hl => hh.2.not_ge (hl.trans hΦ))
    refine ⟨b.block,?_,b.block_cost ht hII hj ((mass.mono S).trans hm) hΦ⟩
    rw [cut,ite_eq_left hh]
    rfl
  exact available_low hh

end Row

namespace Links

variable {K I : Type} [Group K] {R : I → Type} [∀ i, Group (R i)] [∀ i, Finite (R i)]
    (f : ∀ i, K →* R i) (hf : ∀ i, Surjective (f i))
    {j : I → ℕ} (h : ∀ i, Available (R i) (j i) Φ)

noncomputable def choose : Links K R where
  row := f
  onto := hf
  block i := (h i).choose

theorem choose_W (i : I) : (choose f hf h).W i = cut (R i) (j i) Φ :=
  (h i).choose_spec.1

theorem choose_cost (i : I) : ((choose f hf h).block i).Cost Φ :=
  (h i).choose_spec.2

theorem choose_child (i : I) (hn : Nontrivial ((choose f hf h).Child i)) :
    potential ((choose f hf h).Child i) + 1/64 ≤ Φ :=
  (choose f hf h).child_cost (choose_cost f hf h) i hn

theorem choose_selected {i : I} (hs : (choose f hf h).Selected i) :
    Marked (R i) Φ ∧ (choose f hf h).W i = residual (j i) (R i) := by
  have hm := marked_of_cut_ne ((choose_W f hf h i) ▸ hs.marked : cut (R i) (j i) Φ ≠ ⊥)
  exact ⟨hm,by rw [choose_W,cut,ite_eq_left hm]⟩

end Links
end GI.Height.Alignment
