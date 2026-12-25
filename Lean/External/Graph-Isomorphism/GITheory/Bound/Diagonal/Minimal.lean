module

public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# A perfect layer supported on one kernel class

This is the minimal-kernel lemma of S2. The image of an intersection
of normal subgroups contains a given perfect subgroup whenever each
individual image does. If every nontrivial normal subgroup of a row
contains that layer, minimality of its projection kernel suffices.
-/

namespace GI.Faithful.Linked

variable {G T I : Type*} [Group G] [Group T] (p : G →* T) (D : Subgroup T)
    [Group.IsPerfect D]

theorem perfect_inf (A B : Subgroup G) [A.Normal] [B.Normal]
    (ha : D ≤ A.map p) (hb : D ≤ B.map p) : D ≤ (A ⊓ B).map p := by
  have h := Subgroup.map_mono (f := p) (Subgroup.commutator_le_inf A B)
  rw [Subgroup.map_commutator] at h
  exact Subgroup.commutator_eq_self.symm.le.trans ((Subgroup.commutator_mono ha hb).trans h)

theorem perfect_images (hp : Function.Surjective p) (K : I → Subgroup G)
    (s : Set I) (hs : s.Finite) (hn : ∀ i ∈ s, (K i).Normal)
    (hm : ∀ i ∈ s, D ≤ (K i).map p) : D ≤ (⨅ i ∈ s, K i).map p := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp [Subgroup.map_top_of_surjective p hp]
  | @insert i s _ _ ih =>
    have hn' (j) (hj : j ∈ s) := hn j (Set.mem_insert_of_mem _ hj)
    have hm' (j) (hj : j ∈ s) := hm j (Set.mem_insert_of_mem _ hj)
    have h1 := hn i (Set.mem_insert i s)
    have h2 : (⨅ j ∈ s, K j).Normal :=
      Subgroup.normal_iInf_normal (fun j => Subgroup.normal_iInf_normal (hn' j))
    rw [iInf_insert]
    exact perfect_inf p D _ _ (hm i (Set.mem_insert i s)) (ih hn' hm')

variable [Finite I] (K : I → Subgroup G)

def onClass (N : Subgroup G) : Subgroup G := ⨅ j ∈ {j | K j ≠ N}, K j

omit [Finite I] in
theorem onClass_iff (N : Subgroup G) (g : G) :
    g ∈ onClass K N ↔ ∀ j, K j ≠ N → g ∈ K j := by
  simp only [onClass,Subgroup.mem_iInf,Set.mem_ofPred_eq]

theorem minimal_support (hp : Function.Surjective p)
    (major : ∀ A : Subgroup T, A.Normal → A ≠ ⊥ → D ≤ A)
    (hn : ∀ j, (K j).Normal) (hmin : ∀ j, K j ≤ p.ker → K j = p.ker) :
    D ≤ (onClass K p.ker).map p := by
  apply perfect_images p D hp K _ (Set.toFinite _) (fun j _ => hn j)
  intro j hj
  exact major _ ((hn j).map p hp)
    (fun he => hj (hmin j ((Subgroup.map_eq_bot_iff _).mp he)))

theorem independent_lift (hp : Function.Surjective p)
    (major : ∀ A : Subgroup T, A.Normal → A ≠ ⊥ → D ≤ A)
    (hn : ∀ j, (K j).Normal) (hmin : ∀ j, K j ≤ p.ker → K j = p.ker)
    (g : G) (hg : p g ∈ D) :
    ∃ y, g*y⁻¹ ∈ p.ker ∧ ∀ j, K j ≠ p.ker → y ∈ K j := by
  obtain ⟨y,hy,he⟩ := minimal_support p D K hp major hn hmin hg
  exact ⟨y,by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel],
    (onClass_iff K p.ker y).mp hy⟩

end GI.Faithful.Linked
