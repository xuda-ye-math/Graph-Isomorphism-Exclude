module

public import GITheory.Group.Simple.KeepImage

@[expose] public section

/-!
# Pointwise stabilizers and their canonical lifts

Suppose every set of at most k+1 points still gives full image. The
lifts of the stabilizers of nested sets of at most k points are nested
in the reverse direction. Their fixed letters therefore grow with
the chosen point sets.
-/

namespace GI.RightAction

open Simple

variable {G X T : Type*} [Group G] [Group T] (ρ : RightAction G X) (p : G →* T)

def atPoints (s : Finset X) : Subgroup G := ⨅ x ∈ s, ρ.stabilizer x

theorem mem_atPoints (s : Finset X) (g : G) :
    g ∈ ρ.atPoints s ↔ ∀ x ∈ s, ρ.act x g = x := by
  simp only [atPoints,Subgroup.mem_iInf,mem_stabilizer]

theorem atPoints_anti {s t : Finset X} (h : s ⊆ t) : ρ.atPoints t ≤ ρ.atPoints s := by
  intro g hg
  exact (ρ.mem_atPoints s g).mpr (fun _ hx => (ρ.mem_atPoints t g).mp hg _ (h hx))

theorem atPoints_insert [DecidableEq X] (s : Finset X) (x : X) :
    ρ.atPoints (insert x s) = ρ.atPoints s ⊓ ρ.stabilizer x := by
  ext g
  rw [mem_atPoints,Subgroup.mem_inf,mem_atPoints,mem_stabilizer,Finset.forall_mem_insert,and_comm]

def Covers (k : ℕ) := ∀ s : Finset X, s.card ≤ k → (ρ.atPoints s).map p = ⊤

theorem covers_of_no_test (hp : Function.Surjective p) (hnt : ¬ ρ.ShortTest p) :
    ρ.Covers p (1 + Nat.log 2 (Nat.card X)) := by
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [atPoints]
    simpa using Subgroup.map_top_of_surjective p hp
  · apply top_unique
    intro t _
    by_contra ht
    apply hnt
    refine ⟨s,hne,hs,t,?_⟩
    intro g hg he
    exact ht ⟨g,(ρ.mem_atPoints _ _).mpr hg,he⟩

abbrev pointLift (s : Finset X) := coreLift p (ρ.atPoints s)
def liftFixed (s : Finset X) : Set X := {x | ρ.pointLift p s ≤ ρ.stabilizer x}

namespace Covers

variable {ρ p} [Finite G] [IsSimpleGroup T] [Group.IsPerfect T]
  {k : ℕ} (h : ρ.Covers p (k+1)) {s t : Finset X}

include h

theorem lift_insert [DecidableEq X] (hs : s.card < k) (x : X) :
    ρ.pointLift p (insert x s) ≤ ρ.pointLift p s := by
  have ha := h s (by omega)
  have ho : (ρ.pointLift p s ⊓ ρ.stabilizer x).map p = ⊤ := by
    apply ρ.keep_image p x (coreLift.spec ha).2.1 (coreLift.spec ha).2.2
    intro y
    rw [← atPoints_insert,← atPoints_insert]
    have h1 := Finset.card_insert_le x s
    have h2 := Finset.card_insert_le y (insert x s)
    exact h _ (by omega)
  have hle : ρ.pointLift p s ≤ ρ.atPoints s := (coreLift.spec ha).1
  unfold pointLift
  rw [atPoints_insert]
  apply coreLift.restrict ha inf_le_left
  rw [← inf_assoc,inf_eq_left.mpr hle]
  exact ho

theorem lift_anti {s : Finset X} (hst : s ⊆ t) (ht : t.card ≤ k) :
    ρ.pointLift p t ≤ ρ.pointLift p s := by
  classical
  by_cases he : s = t
  · exact he.symm ▸ le_rfl
  obtain ⟨x,hxt,hxs⟩ := Finset.exists_of_ssubset (show s ⊂ t from
    ⟨hst,fun hle => he (Finset.Subset.antisymm hst hle)⟩)
  have hs := Finset.card_lt_card (show s ⊂ t from ⟨hst,fun hle => hxs (hle hxt)⟩)
  exact (lift_anti (Finset.insert_subset hxt hst) ht).trans
    (h.lift_insert (lt_of_lt_of_le hs ht) x)
termination_by k - s.card
decreasing_by
  classical
  rw [Finset.card_insert_of_notMem hxs]; omega

theorem fixed_mono (hst : s ⊆ t) (ht : t.card ≤ k) :
    ρ.liftFixed p s ⊆ ρ.liftFixed p t := fun _ hx => (h.lift_anti hst ht).trans hx

omit [IsSimpleGroup T] in
theorem fixed_self (hs : s.card ≤ k+1) : (s : Set X) ⊆ ρ.liftFixed p s := by
  intro x hx g hg
  exact (ρ.mem_atPoints _ _).mp ((coreLift.spec (h s hs)).1 hg) x hx

omit [IsSimpleGroup T] in
theorem fixed_extend (hs : s.card ≤ k+1) (hst : s ⊆ t)
    (ht : (t : Set X) ⊆ ρ.liftFixed p s) : ρ.pointLift p t = ρ.pointLift p s := by
  apply coreLift.fixed (h s hs) (ρ.atPoints_anti hst)
  intro g hg
  exact (ρ.mem_atPoints t g).mpr (fun x hx => ht hx hg)

theorem fixed_proper (hs : s.card ≤ k+1) (hf : Function.Injective ρ.toPerm) :
    ρ.liftFixed p s ≠ Set.univ := by
  intro he
  have hle : ρ.pointLift p s ≤ ρ.toPerm.ker := by
    intro g hg
    apply (ρ.ker_iff_fixed g).mpr
    intro x
    have hx : x ∈ ρ.liftFixed p s := he.symm ▸ Set.mem_univ _
    exact hx hg
  rw [MonoidHom.ker_eq_bot _ hf] at hle
  have hfull : (ρ.pointLift p s).map p = ⊤ := (coreLift.spec (h s hs)).2.2
  rw [bot_unique hle,Subgroup.map_bot] at hfull
  exact bot_ne_top hfull

end Covers

end GI.RightAction
