module

public import GITheory.Group.Height.Volume
public import GITheory.Group.Simple.Power
public import GITheory.Group.Simple.Factors

@[expose] public section

/-!
# Detection by simple and abelian quotients

The abelian quotient already detects everything outside the derived
subgroup. The remaining requirement asks for enough nonabelian simple
quotients to distinguish elements in that subgroup.
-/

namespace GI.Height

universe u

open Function

def Layer (G : Type u) [Group G] : Prop :=
  ∀ x : G, x ∈ commutator G →
    (∀ (T : Type u) [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
      (p : G →* T), Surjective p → p x = 1) → x = 1

namespace Layer

variable {G H T : Type u} [Group G] [Group H] [Group T]

theorem abelian (G : Type u) [Group G] [h : IsMulCommutative G] : Layer G := by
  intro x hx _
  rwa [(commutator_eq_bot_iff G).mpr h,Subgroup.mem_bot] at hx

theorem of_solvable (h : Layer G) [Group.IsSolvable G] : IsMulCommutative G := by
  apply (commutator_eq_bot_iff G).mp
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr (h x hx ?_)
  intro T _ _ _ p hp
  exact (Group.IsPerfect.not_isSolvable T (Group.isSolvable_of_surjective hp)).elim

theorem simple (T : Type u) [Group T] [IsSimpleGroup T] [Group.IsPerfect T] : Layer T :=
  fun _ _ h => h T (MonoidHom.id _) surjective_id

theorem minimal [Finite G] {M : Subgroup G} [M.Normal] (h : MinimalNormal M) : Layer M := by
  by_cases ha : IsMulCommutative M
  · exact abelian M
  have : Nontrivial M := M.nontrivial_iff_ne_bot.mpr h.nontrivial
  obtain ⟨N,_,_⟩ := exists_simple_quotient M
  let p := QuotientGroup.mk' N
  have hp := QuotientGroup.mk'_surjective N
  have := Simple.perfect_of_nonabelian (h.quotient_nonabelian ha p hp)
  intro x _ hx
  exact h.separates p hp x fun g => hx _ (MinimalNormal.conjugate p g)
    (MinimalNormal.conjugate_surjective p hp g)

theorem central (h : Layer G) (f : G →* H) (hf : Surjective f)
    (hz : f.ker ≤ Subgroup.center G) : Layer H := by
  intro y hy hd
  have he : (commutator G).map f = commutator H := by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hf,commutator_def]
  rw [← he] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  suffices x = 1 by rw [this,map_one]
  apply h x hx
  intro T _ _ _ p hp
  have hk : f.ker ≤ p.ker := by
    intro a ha
    rw [MonoidHom.mem_ker,← Subgroup.mem_bot,← Simple.center_bot,Subgroup.mem_center_iff]
    intro t
    obtain ⟨g,rfl⟩ := hp t
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp (hz ha) g]
  obtain ⟨q,hq⟩ := Simple.descend f hf p hk
  exact (hq x).symm.trans (hd T q fun t => by
    obtain ⟨g,rfl⟩ := hp t
    exact ⟨f g,hq g⟩)

theorem equiv (h : Layer G) (e : G ≃* H) : Layer H :=
  h.central e.toMonoidHom e.surjective
    ((e.toMonoidHom.ker_eq_bot_iff.mpr e.injective).le.trans bot_le)

theorem through (h : Layer H) (p : G →* H) (hp : Surjective p) (x : G)
    (hx : x ∈ commutator G)
    (hd : ∀ (T : Type u) [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
      (q : G →* T), Surjective q → q x = 1) : p x = 1 := by
  apply h
  · have he : p x ∈ (commutator G).map p := ⟨x,hx,rfl⟩
    rwa [map_commutator_eq,MonoidHom.range_eq_top.mpr hp,← commutator_def] at he
  exact fun T _ _ _ q hq => hd T (q.comp p) (hq.comp hp)

theorem prod (hg : Layer G) (hh : Layer H) : Layer (G × H) := by
  intro x hx hd
  exact Prod.ext (hg.through (MonoidHom.fst _ _) (fun g => ⟨(g,1),rfl⟩) x hx hd)
    (hh.through (MonoidHom.snd _ _) (fun h => ⟨(1,h),rfl⟩) x hx hd)

end Layer
end GI.Height


