module

public import GIReduce.Table.Fixed.Split.Quotient

@[expose] public section

/-!
# Cheap splits detected by commutators

Try each upper generator and each commutator of two upper generators.
If no test succeeds, each of these elements outside the lower subgroup
normally generates the whole section. In particular the section is
either abelian or perfect. No enumeration of the section is used here.
-/

namespace GI.Tables.Fixed.Node

open GI.ChiefStep

variable {d k : ℕ} {x : ImageTask d k} (B U : Node x)

def seeds := U.gens ++ NormalList.commutators U.gens U.gens

theorem seeds_length : U.seeds.length ≤ x.b ^ 2 + x.b ^ 4 := by
  rw [seeds, List.length_append, NormalList.commutators_length, show 4 = 2 + 2 from rfl,
    Nat.pow_add]
  exact Nat.add_le_add U.length (Nat.mul_le_mul U.length U.length)

theorem bracket :
    Subgroup.normalClosure {z | z ∈ NormalList.commutators U.gens U.gens} = ⁅U.group, U.group⁆ := by
  have hU : (listGroup U.gens).Normal := U.generated.symm ▸ U.normal
  have he := NormalList.commutators_generate U.gens U.gens
  rwa [U.generated] at he

theorem seed_mem {g : x.P} (hg : g ∈ U.seeds) : g ∈ U.group := by
  rcases List.mem_append.mp hg with h | h
  · rw [← U.generated]
    exact Subgroup.subset_closure h
  · apply Subgroup.commutator_le_self U.group
    rw [← U.bracket]
    exact Subgroup.subset_normalClosure h

theorem seed_generates (h : B.group ≤ U.group) (hn : B.find U U.seeds = none)
    {g : x.P} (hg : g ∈ U.seeds) (hb : g ∉ B.group) : (B.grow g).group = U.group := by
  have hu := U.seed_mem hg
  exact le_antisymm (B.grow_le h hu) (by
    by_contra he
    exact B.absent U hn _ hg ⟨hu, hb, he⟩)

theorem dichotomy (h : B.group ≤ U.group) (hn : B.find U U.seeds = none) :
    IsMulCommutative (sectionGroup B.group U.group) ∨
      Group.IsPerfect (sectionGroup B.group U.group) := by
  let q := QuotientGroup.mk' B.group
  have hq : q.ker = B.group := QuotientGroup.ker_mk' _
  by_cases hle : ⁅U.group, U.group⁆ ≤ B.group
  · left
    have he := (Subgroup.map_eq_bot_iff (f := q) _).mpr (hle.trans hq.ge)
    rw [Subgroup.map_commutator, Subgroup.commutator_eq_bot_iff_le_centralizer] at he
    rw [isMulCommutative_iff]
    exact fun a b => Subtype.ext (Subgroup.mem_centralizer_iff.mp (he b.property) a.val a.property)
  right
  have hex : ∃ g ∈ NormalList.commutators U.gens U.gens, g ∉ B.group := by
    by_contra! hc
    apply hle
    rw [← U.bracket]
    exact Subgroup.normalClosure_le_normal (fun _ hg => hc _ hg)
  obtain ⟨g, hg, hb⟩ := hex
  have he : g ∈ ⁅U.group, U.group⁆ := by
    rw [← U.bracket]
    exact Subgroup.subset_normalClosure hg
  have hl : U.group ≤ B.group ⊔ ⁅U.group, U.group⁆ := by
    have hw := B.seed_generates U h hn (List.mem_append_right U.gens hg) hb
    exact hw.ge.trans (B.grow_le le_sup_left ((show ⁅U.group, U.group⁆ ≤ B.group ⊔ ⁅U.group, U.group⁆ from le_sup_right) he))
  have he' := Subgroup.map_mono (f := q) hl
  have hbq : B.group.map q = ⊥ := (Subgroup.map_eq_bot_iff _).mpr hq.ge
  rw [Subgroup.map_sup, hbq, bot_sup_eq, Subgroup.map_commutator] at he'
  exact Subgroup.isPerfect_iff.mpr (le_antisymm (Subgroup.commutator_le_self _) he')

end GI.Tables.Fixed.Node
