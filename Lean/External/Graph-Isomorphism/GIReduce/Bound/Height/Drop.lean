module

public import GIReduce.Bound.Height.Candidate

@[expose] public section

/-!
# The unique step detected by a simple quotient

A surjection to a simple perfect group, trivial on the lower endpoint
and nontrivial on the upper one, restricts to an isomorphism of the
chief section with the target.
-/

namespace GI.Height.Compute

open Service ChiefStep Subgroup Vector.Affine.Search Function

variable {G T : Type} [Group G] [Group T] [IsSimpleGroup T] {n : ℕ}

def Drops (B U : Subgroup G) (p : G →* T) : Prop :=
  B ≤ p.ker ∧ ¬ U ≤ p.ker

namespace Drops

variable {B U : Subgroup G} [B.Normal] [hU : U.Normal] {p : G →* T}

theorem factor (h : Drops B U p) (hp : Surjective p) :
    ∃ u : sectionGroup B U →* T, Surjective u ∧
      ∀ x : U, u ((QuotientGroup.mk' B).subgroupMap U x) = p x.val := by
  let q := QuotientGroup.mk' B
  obtain ⟨u,hu⟩ := Simple.descend q (QuotientGroup.mk'_surjective _) p
    ((QuotientGroup.ker_mk' _).le.trans h.1)
  have ht : U.map p = ⊤ :=
    (hU.map _ hp).eq_bot_or_eq_top.resolve_left (mt (Subgroup.map_eq_bot_iff _).mp h.2)
  refine ⟨u.comp (sectionGroup B U).subtype,?_,fun x => hu x.val⟩
  intro t
  obtain ⟨x,hx,rfl⟩ := ht.ge (mem_top t)
  exact ⟨q.subgroupMap U ⟨x,hx⟩,hu x⟩

theorem perfect [Group.IsPerfect T] (h : Drops B U p) (hp : Surjective p) :
    ¬ IsMulCommutative (sectionGroup B U) := by
  obtain ⟨_,hu,_⟩ := h.factor hp
  intro ha
  exact Group.IsPerfect.not_isMulCommutative T hu.isMulCommutative

theorem identify (h : Drops B U p) (hp : Surjective p) (hc : ChiefStep B U) :
    ∃ u : sectionGroup B U ≃* T,
      ∀ x : U, u ((QuotientGroup.mk' B).subgroupMap U x) = p x.val := by
  obtain ⟨u,hu,he⟩ := h.factor hp
  have hi : p.ker ⊓ U = B :=
    (hc.gap _ inferInstance (le_inf h.1 hc.strict.le) inf_le_right).resolve_right
      fun e => h.2 (e.ge.trans inf_le_left)
  have hk : u.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro t ht
    obtain ⟨x,rfl⟩ := (QuotientGroup.mk' B).subgroupMap_surjective U t
    have hx : p x.val = 1 := (he x).symm.trans (MonoidHom.mem_ker.mp ht)
    exact mem_bot.mpr (Subtype.ext ((QuotientGroup.eq_one_iff _).mpr
      (hi.le ⟨MonoidHom.mem_ker.mpr hx,x.property⟩)))
  exact ⟨MulEquiv.ofBijective u ⟨(MonoidHom.ker_eq_bot_iff u).mp hk,hu⟩,he⟩

theorem simple (h : Drops B U p) (hp : Surjective p) (hc : ChiefStep B U) :
    IsSimpleGroup (sectionGroup B U) := by
  obtain ⟨e,_⟩ := h.identify hp hc
  exact e.isSimpleGroup

end Drops

structure Factor (G : Type) [Group G] (n : ℕ) extends Candidate G n where
  simple : IsSimpleGroup toCandidate.S

attribute [instance] Factor.simple

namespace Candidate

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (B : Node G (Fintype.card X)) (u : B.Head)

def filter : Option (Factor G (Fintype.card X)) := by
  letI := u.upper.included D (B.derivedOver D u.upper s hs)
  if ht : u.upper.group ≤ (B.derivedOver D u.upper s hs).group then
    have hp := (B.section_perfect D u.upper s hs).mp ht
    have := B.section_nontrivial u.upper u.strict
    have hc := (u.kind.resolve_left (Group.IsPerfect.not_isMulCommutative _)).2
    let y : Candidate G (Fintype.card X) :=
      ⟨B,u.upper,hc,hp,⟨u.seed,(u.witness hp).1⟩,(u.witness hp).2⟩
    letI := y.simple D
    if he : IsSimpleGroup y.S then exact some ⟨y,he⟩
    else exact none
  else exact none

theorem filter_sound {y : Factor G (Fintype.card X)} (he : filter D s hs B u = some y) :
    y.lower = B ∧ y.upper = u.upper := by
  unfold filter at he
  split at he
  · dsimp only at he
    split at he
    · cases he
      exact ⟨rfl,rfl⟩
    contradiction
  contradiction

theorem filter_complete [Group.IsPerfect T] {p : G →* T} (hp : Surjective p)
    (h : Drops B.group u.upper.group p) :
    ∃ y, filter D s hs B u = some y := by
  obtain ⟨ht,hc⟩ := u.kind.resolve_left (h.perfect hp)
  unfold filter
  split
  · dsimp only
    split
    · exact ⟨_,rfl⟩
    · rename_i hn
      exact (hn (h.simple hp hc)).elim
  rename_i hn
  exact (hn ((B.section_perfect D u.upper s hs).mpr ht)).elim

end Candidate
end GI.Height.Compute

