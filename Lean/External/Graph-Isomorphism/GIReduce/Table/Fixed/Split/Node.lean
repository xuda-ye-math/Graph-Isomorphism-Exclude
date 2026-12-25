module

public import GIReduce.Table.Fixed.SoclePrice
public import GIReduce.Table.Fixed.Dual

@[expose] public section

/-!
# Normal subgroups as nodes of a series construction

A node carries an explicit short list in the faithful image. All tests
below are computed by membership on the b-point domain. The logarithmic
rank is a termination and cost measure only.
-/

namespace GI.Tables.Fixed

open GI.Faithful

variable {d k : ℕ}

structure Node (x : ImageTask d k) where
  group : Subgroup x.P
  normal : group.Normal
  gens : List x.P
  generated : listGroup gens = group
  length : gens.length ≤ x.b ^ 2

attribute [instance] Node.normal

namespace Node

variable (x : ImageTask d k)

def bot : Node x := ⟨⊥, inferInstance, [], by simp [listGroup], Nat.zero_le _⟩
def top : Node x := ⟨⊤, inferInstance, x.gens, x.generated, x.length⟩

theorem nontrivial : Nontrivial x.P := by
  have hn := x.primitive.nontrivial
  obtain ⟨a, b, h⟩ := exists_pair_ne (Fin x.b)
  obtain ⟨g, hg⟩ := x.primitive.transitive a b
  exact ⟨⟨g, 1, fun e => h (by rw [e, RightAction.act_one] at hg; exact hg)⟩⟩

theorem proper : (bot x).group < (top x).group := by
  have := nontrivial x
  exact bot_lt_top

variable {x} (B U : Node x)

def ofFirst (F : First x) : Node x :=
  ⟨F.U, F.normal, F.gens, F.generated, F.length⟩

def first (h : ChiefStep (bot x).group U.group) : First x :=
  ⟨U.group, U.normal, ⟨h.strict.ne', fun K hk hle => h.gap K hk bot_le hle⟩,
    U.gens, U.generated, U.length⟩

def factor (h : ChiefStep B.group U.group) : Factor x.b B.group U.group :=
  ⟨B.gens, U.gens, B.generated, U.generated, B.length, U.length, h⟩

def contains (g : x.P) := Fibers.member x.base B.gens g

theorem contains_iff (g : x.P) : B.contains g ↔ g ∈ B.group := by
  rw [contains, Fibers.member_spec _ _ _, B.generated]

abbrev membership : DecidablePred (· ∈ B.group) :=
  fun g => decidable_of_iff _ (B.contains_iff g)

def included := B.gens.all U.contains

theorem included_iff : B.included U ↔ B.group ≤ U.group := by
  rw [included, List.all_eq_true, ← B.generated, listGroup, Subgroup.closure_le]
  exact ⟨fun h _ hg => (U.contains_iff _).mp (h _ hg),
    fun h _ hg => (U.contains_iff _).mpr (h hg)⟩

abbrev leTest : Decidable (B.group ≤ U.group) := decidable_of_iff _ (B.included_iff U)

abbrev ltTest : Decidable (B.group < U.group) :=
  letI := B.leTest U
  letI := U.leTest B
  decidable_of_iff _ (lt_iff_le_not_ge (a := B.group) (b := U.group)).symm

noncomputable def rank := Nat.log 2 (Nat.card B.group)

theorem rank_mono (h : B.group < U.group) : B.rank < U.rank := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [Nat.pow_succ']
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.card_pos (α := B.group)).ne')).trans (subgroup_doubles h)

theorem rank_bound : B.rank ≤ x.b ^ 2 := by
  have h := card_le_degree_pow (RightAction.ofPerm x.P.subtype) (by
    rw [RightAction.toPerm_ofPerm]; exact x.P.subtype_injective)
  rw [Nat.card_fin, ← Nat.pow_two] at h
  have he := Nat.log_mono_right (b := 2) ((Subgroup.card_le_card_group B.group).trans h)
  rwa [Nat.log_pow (by decide : 1 < 2)] at he

end Node

inductive Verdict {x : ImageTask d k} (B U : Node x)
  | chief (h : ChiefStep B.group U.group)
  | split (M : Node x) (low : B.group < M.group) (high : M.group < U.group)

structure Splitter (d k : ℕ) where
  ask (x : ImageTask d k) (B U : Node x) (h : B.group < U.group) : Verdict B U × ℕ

end GI.Tables.Fixed
