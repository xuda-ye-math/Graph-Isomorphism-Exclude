module

public import GITheory.Group.Simple.Power
public import GITheory.Group.Sift

@[expose] public section

/-!
# Chief series and extraction of a minimal normal subgroup

A chief step has normal endpoints with no intermediate normal subgroup
of the ambient group. Its image modulo the lower endpoint is minimal
normal. If a normal subgroup meets the upper endpoint nontrivially
and the lower endpoint trivially then its intersection with the upper
endpoint is itself minimal normal in the ambient group.
-/

namespace GI

universe u

variable {G : Type u} [Group G]

structure ChiefStep (B U : Subgroup G) [B.Normal] [U.Normal] : Prop where
  strict : B < U
  gap : ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ U → N = B ∨ N = U

namespace ChiefStep

variable {B U : Subgroup G} [B.Normal] [hu : U.Normal]

abbrev sectionGroup (B U : Subgroup G) [B.Normal] :=
  U.map (QuotientGroup.mk' B)

theorem section_normal : (sectionGroup B U).Normal :=
  hu.map _ (QuotientGroup.mk'_surjective B)

theorem section_minimal (h : ChiefStep B U) :
    let _ := section_normal (B := B) (U := U)
    MinimalNormal (sectionGroup B U) := by
  let q := QuotientGroup.mk' B
  let _ := section_normal (B := B) (U := U)
  constructor
  · intro he
    have hle := (Subgroup.map_eq_bot_iff _).mp he
    rw [QuotientGroup.ker_mk'] at hle
    exact h.strict.not_ge hle
  · intro K hk hle
    have hb : B ≤ K.comap q := (QuotientGroup.ker_mk' B).symm.le.trans (q.ker_le_comap K)
    have hu' : K.comap q ≤ U := by
      have hh := Subgroup.comap_mono (f := q) hle
      change K.comap q ≤ (U.map q).comap q at hh
      rw [Subgroup.comap_map_eq, show q.ker = B from QuotientGroup.ker_mk' _,
        sup_eq_left.mpr h.strict.le] at hh
      exact hh
    rcases h.gap _ (hk.comap q) hb hu' with he | he
    · left
      apply Subgroup.comap_injective (QuotientGroup.mk'_surjective B)
      exact he.trans (QuotientGroup.ker_mk' B).symm
    · right
      rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective B) K]
      exact congrArg (Subgroup.map q) he

theorem first_intersection (h : ChiefStep B U) (K : Subgroup G) [K.Normal]
    (hzero : K ⊓ B = ⊥) (hne : K ⊓ U ≠ ⊥) : MinimalNormal (K ⊓ U) := by
  refine ⟨hne, ?_⟩
  intro N hn hle
  have hnk : N ≤ K := hle.trans inf_le_left
  have hnu : N ≤ U := hle.trans inf_le_right
  rcases h.gap (N ⊔ B) inferInstance le_sup_right (sup_le hnu h.strict.le) with hb | hu'
  · left
    have hnb : N ≤ B := le_sup_left.trans hb.le
    exact bot_unique ((le_inf hnk hnb).trans hzero.le)
  · right
    refine le_antisymm hle ?_
    intro x hx
    have hx' : x ∈ N ⊔ B := hu'.symm ▸ hx.2
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
    have hz' : z ∈ K ⊓ B := ⟨(K.mul_mem_cancel_left (hnk hy)).mp hx.1, hz⟩
    rw [hzero, Subgroup.mem_bot] at hz'
    rwa [hz', mul_one]

end ChiefStep

/-- Ascending series, with the ambient group kept fixed throughout.
The terminal subgroup is an index of the type. -/
inductive ChiefSeries (G : Type u) [Group G] : Subgroup G → Type u where
  | bot : ChiefSeries G ⊥
  | step {B U : Subgroup G} [B.Normal] [U.Normal] (rest : ChiefSeries G B)
      (h : ChiefStep B U) : ChiefSeries G U

namespace ChiefSeries

variable {U : Subgroup G}

theorem exists_for [Finite G] (U : Subgroup G) [U.Normal] : Nonempty (ChiefSeries G U) := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  by_cases he : U = ⊥
  · subst U; exact ⟨.bot⟩
  let s := {B : Subgroup G | B.Normal ∧ B < U}
  obtain ⟨B, ⟨hb, hbu⟩, hmax⟩ := (Set.toFinite s).exists_maximal
    ⟨⊥, Subgroup.normal_bot, bot_lt_iff_ne_bot.mpr he⟩
  have hlt := Subgroup.card_lt_of_lt hbu
  obtain ⟨c⟩ := exists_for B
  refine ⟨.step c ⟨hbu, ?_⟩⟩
  intro N hn hbn hnu
  rcases hnu.eq_or_lt with he | hl
  · exact Or.inr he
  · exact Or.inl (le_antisymm (hmax ⟨hn, hl⟩ hbn) hbn)
termination_by Nat.card U

def levels : {U : Subgroup G} → ChiefSeries G U → List (Subgroup G)
  | _, .bot => []
  | U, @step _ _ _ _ _ _ rest _ => rest.levels ++ [U]

theorem length_bound [Finite G] (c : ChiefSeries G U) : 2 ^ c.levels.length ≤ Nat.card U := by
  induction c with
  | bot => simp [levels]
  | step rest h ih =>
    rw [levels, List.length_append, List.length_singleton, pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans (subgroup_doubles h.strict)

/-- This scan uses intersections and equality with the trivial subgroup.
The cost of these operations depends on the underlying presentation. -/
def first [DecidableEq (Subgroup G)] (K : Subgroup G) :
    {U : Subgroup G} → ChiefSeries G U → Subgroup G
  | _, .bot => ⊥
  | U, @step _ _ B _ _ _ rest _ => if K ⊓ B = ⊥ then K ⊓ U else rest.first K

theorem first_spec [DecidableEq (Subgroup G)] (c : ChiefSeries G U) (K : Subgroup G)
    [K.Normal] (hne : K ⊓ U ≠ ⊥) :
    ∃ _ : (c.first K).Normal, c.first K ≤ K ∧ MinimalNormal (c.first K) := by
  induction c with
  | bot => simp at hne
  | @step B U _ _ rest h ih =>
    rw [first]
    split
    · exact ⟨inferInstance, inf_le_left, h.first_intersection _ ‹_› hne⟩
    · exact ih ‹_›

theorem find_minimal [DecidableEq (Subgroup G)] (c : ChiefSeries G ⊤) (K : Subgroup G)
    [K.Normal] (hne : K ≠ ⊥) :
    ∃ _ : (c.first K).Normal, c.first K ≤ K ∧ MinimalNormal (c.first K) :=
  c.first_spec K (by simpa using hne)

end ChiefSeries

end GI
