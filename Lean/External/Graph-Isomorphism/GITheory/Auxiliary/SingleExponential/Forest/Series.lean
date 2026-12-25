module

public import GITheory.Group.Height.Extension
public import GITheory.Group.Simple.Subnormal

@[expose] public section

/-!
# Large alternating composition series

Count the simple factors outside the permitted family. Vanishing of the
count is independent of the chosen composition chain and is preserved
under normal subgroups, quotients and subdirect products.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Forest

open Height Equiv
open scoped Classical

def Large (T : Type) [Group T] : Prop :=
  ∃ n : ℕ, 1024 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))

def defects : Weight.{0} ℕ where
  get T := if Large T then 0 else 1
  congr := by
    intro G H _ _ e
    have he : Large G ↔ Large H :=
      ⟨fun ⟨n,hn,⟨f⟩⟩ => ⟨n,hn,⟨e.symm.trans f⟩⟩,
       fun ⟨n,hn,⟨f⟩⟩ => ⟨n,hn,⟨e.trans f⟩⟩⟩
    rw [he]

def Series (G : Type) [Group G] [Finite G] : Prop := defects.total G = 0

namespace Series

variable {G H T : Type} [Group G] [Group H] [Group T] [Finite G] [Finite H] [Finite T]

theorem trivial (G : Type) [Group G] [Finite G] [Subsingleton G] : Series G :=
  defects.total_zero G

theorem simple [IsSimpleGroup T] : Series T ↔ Large T := by
  rw [Series, defects.total_simple]
  simp [defects]

theorem alternating {X : Type} [Fintype X] [DecidableEq X]
    (hx : 1024 ≤ Nat.card X) : Series (alternatingGroup X) := by
  have := alternatingGroup.isSimpleGroup (show 5 ≤ Nat.card X by omega)
  exact simple.mpr ⟨_, hx, ⟨(Finite.equivFin X).altCongrHom⟩⟩

theorem iff_chain (c : CompositionChain G) :
    Series G ↔ c.All (fun T _ => Large T) := by
  revert ‹Finite G›
  induction c with
  | trivial G => intro _; exact iff_of_true (trivial G) True.intro
  | @step G _ N hn hs c ih =>
    intro _
    change Series G ↔ Large (G ⧸ N) ∧ _
    rw [← simple, ← ih, Series, Series, Series, defects.quotient N, Nat.add_eq_zero_iff, and_comm]

theorem transport (h : Series G) (e : G ≃* H) : Series H :=
  (defects.total_congr e).symm.trans h

theorem image (h : Series G) (p : G →* H) (hp : Function.Surjective p) : Series H := by
  rw [Series, defects.surjection p hp, Nat.add_eq_zero_iff] at h
  exact h.2

theorem normal (h : Series G) (N : Subgroup G) [N.Normal] : Series N := by
  rw [Series, defects.quotient N, Nat.add_eq_zero_iff] at h
  exact h.1

theorem subnormal (h : Series G) {N : Subgroup G} (hn : N.IsSubnormal) : Series N := by
  induction hn with
  | top => exact h.transport Subgroup.topEquiv.symm
  | step _ K hl _ hn ih => exact (ih.normal _).transport (Subgroup.subgroupOfEquivOfLe hl)

theorem extension (p : G →* H) (hp : Function.Surjective p)
    (hk : Series p.ker) (h : Series H) : Series G := by
  rw [Series, defects.surjection p hp, Nat.add_eq_zero_iff]
  exact ⟨hk,h⟩

theorem product (hg : Series G) (hh : Series H) : Series (G × H) := by
  rw [Series, defects.prod, Nat.add_eq_zero_iff]
  exact ⟨hg,hh⟩

theorem subdirect {ι : Type*} {A : ι → Type} [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (s : Set ι) (hs : s.Finite) (p : ∀ i, G →* A i)
    (hi : ∀ i ∈ s, Series (p i).range) (hj : ∀ g, (∀ i ∈ s, p i g = 1) → g = 1) :
    Series G := by
  induction s, hs using Set.Finite.induction_on generalizing G with
  | empty =>
    have : Subsingleton G := ⟨fun x y => (hj x (by simp)).trans (hj y (by simp)).symm⟩
    exact trivial G
  | @insert i s _ _ ih =>
    rw [Series, defects.kernel (p i), Nat.add_eq_zero_iff]
    refine ⟨ih (fun j => (p j).comp (p i).ker.subtype) ?_ ?_,hi i (Set.mem_insert _ _)⟩
    · intro j hj
      rw [MonoidHom.range_comp, Subgroup.subtype_range]
      let r := (p i).ker.map (p j).rangeRestrict
      have hr : r.Normal := (p i).normal_ker.map _ (p j).rangeRestrict_surjective
      exact ((hi j (Set.mem_insert_of_mem _ hj)).normal r).transport
        (r.equivMapOfInjective (p j).range.subtype (p j).range.subtype_injective |>.trans
          (MulEquiv.subgroupCongr (by rw [show r = _ from rfl, Subgroup.map_map]; rfl)))
    · intro g hg
      apply Subtype.ext
      apply hj
      intro j h
      rcases h with rfl | h
      · exact MonoidHom.mem_ker.mp g.property
      · exact hg j h

theorem perfect (h : Series G) : Group.IsPerfect G := by
  apply Group.subsingleton_abelianization_iff_isPerfect.mp
  by_contra! hn
  have : Finite (Group.Abelianization G) := Finite.of_surjective _
    (Group.Abelianization.surjective_of G)
  obtain ⟨N,_,hs⟩ := exists_simple_quotient (Group.Abelianization G)
  have h₁ := h.image Group.Abelianization.of (Group.Abelianization.surjective_of G)
  have h₂ := h₁.image _ (QuotientGroup.mk'_surjective N)
  obtain ⟨n,hn,⟨e⟩⟩ := simple.mp h₂
  have : Group.IsPerfect (alternatingGroup (Fin n)) :=
    Alternating.perfect (by rw [Nat.card_fin]; omega)
  have : IsMulCommutative (alternatingGroup (Fin n)) := e.surjective.isMulCommutative
  have := alternatingGroup.isSimpleGroup (show 5 ≤ Nat.card (Fin n) by rw [Nat.card_fin]; omega)
  exact Group.IsPerfect.not_isMulCommutative (alternatingGroup (Fin n)) inferInstance

theorem centerless (h : Series G) : Subgroup.center G = ⊥ := by
  have := (h.normal (Subgroup.center G)).perfect
  have : Subsingleton (Subgroup.center G) := Group.IsPerfect.subsingleton_of_isMulCommutative
  exact bot_unique fun x hx =>
    Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim
      (⟨x,hx⟩ : Subgroup.center G) 1))

end Series

end GI.Auxiliary.SingleExponential.Forest
