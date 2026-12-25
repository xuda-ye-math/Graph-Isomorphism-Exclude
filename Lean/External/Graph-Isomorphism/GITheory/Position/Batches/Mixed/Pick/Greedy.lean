module

public import GITheory.Vector.Selection.Large

@[expose] public section

/-!
# Small unions under a subgroup of bounded index

If enough points lie in invariant sets of size at most n, a union of
these sets has size between n and 2n. Trimming a bounded union costs
at most the number of its subsets in the orbit length.
-/

noncomputable section
namespace GI.Position.Batches.Mixed.Pick

open GI.Selection GI.Tables.Subset

variable {G X : Type} [Group G] {t n : ℕ}

/-- Bound the nonabelian simple sections by their orders. -/
def SimpleBound (t : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (T : Type) [Group T] [IsSimpleGroup T], IsSection G T → ¬ IsMulCommutative T →
    Nat.card T ≤ 2^t

theorem SimpleBound.section {H : Type} [Group H] (h : SimpleBound t G) (hs : IsSection G H) :
    SimpleBound t H := fun T _ _ ht => h T (hs.trans ht)

theorem SimpleBound.gamma {d : ℕ} (h : Gamma d G) (hd : d.factorial ≤ 2^t) :
    SimpleBound t G :=
  fun T _ _ hs hn => (Sizes.of_gamma h T hs hn).trans hd

def Holds (ρ : RightAction G X) (K : Subgroup G) (B : Finset X) : Prop :=
  ∀ g ∈ K, ∀ x ∈ B, ρ.act x g ∈ B

variable {ρ : RightAction G X} {K : Subgroup G} {B : Finset X}

theorem Holds.perm (h : Holds ρ K B) {g : G} (hg : g ∈ K) (x : X) :
    ρ.toPerm g x ∈ B ↔ x ∈ B := by
  rw [RightAction.toPerm_apply]
  exact ⟨fun hx => ρ.inv_act x g ▸ h g hg _ hx, h _ (K.inv_mem hg) _⟩

theorem Holds.stable [DecidableEq X] (h : Holds ρ K B) : Stable ρ K B := by
  intro g hg
  ext x
  rw [mem_act]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact h g hg y hy
  · exact fun hx => ⟨_,h _ (K.inv_mem hg) _ hx,ρ.inv_act _ _⟩

theorem greedy [Fintype X] (V : Finset X) (hn : 0 < n) (hv : n ≤ V.card)
    (h : ∀ x ∈ V, ∃ W : Finset X, x ∈ W ∧ W.card ≤ n ∧ Holds ρ K W) :
    ∃ B : Finset X, n ≤ B.card ∧ B.card ≤ 2*n ∧ Holds ρ K B := by
  classical
  let family := Finset.univ.filter fun W : Finset X => W.card ≤ n ∧ Holds ρ K W
  let U := family.biUnion id
  have hU : V ⊆ U := by
    intro x hx
    obtain ⟨W,hw,hc,hs⟩ := h x hx
    exact Finset.mem_biUnion.mpr ⟨W,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hs⟩,hw⟩
  have all (s : Finset (Finset X)) (hs : s ⊆ family) : Holds ρ K (s.biUnion id) := by
    intro g hg x hx
    obtain ⟨W,hw,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨W,hw,(Finset.mem_filter.mp (hs hw)).2.2 g hg _ hx⟩
  let sets := family.powerset.filter fun s => n ≤ (s.biUnion id).card
  have hsets : sets.Nonempty :=
    ⟨family,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
      hv.trans (Finset.card_le_card hU)⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image sets Finset.card hsets
  obtain ⟨hf,hh⟩ := Finset.mem_filter.mp hs
  have hs' := Finset.mem_powerset.mp hf
  refine ⟨_,hh,?_,all s hs'⟩
  obtain ⟨w,hw⟩ : s.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hh
    simp at hh
    omega
  have hlt : ((s.erase w).biUnion id).card < n := by
    by_contra! he
    exact (Finset.card_erase_lt_of_mem hw).not_ge (hmin _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hs'),he⟩))
  conv_lhs => rw [← Finset.insert_erase hw,Finset.biUnion_insert]
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.mem_filter.mp (hs' hw)).2.1 hlt.le)

theorem trim [DecidableEq X] [Finite G] (h : Holds ρ K B)
    (hn : n ≤ B.card) :
    ∃ F : Finset X, F.card = n ∧ volume (action ρ) ⊤ F ≤ K.index * 2^B.card := by
  obtain ⟨F,hf,hc⟩ := Finset.exists_subset_card_eq hn
  refine ⟨F,hc,(volume_stabilizer (action ρ) ⊤ K F).trans ?_⟩
  apply Nat.mul_le_mul_left
  exact volume_under (ρ.comap K.subtype) ((⊤ : Subgroup G).comap K.subtype) B F hf
    (fun g _ => h.stable _ g.property)

end GI.Position.Batches.Mixed.Pick
