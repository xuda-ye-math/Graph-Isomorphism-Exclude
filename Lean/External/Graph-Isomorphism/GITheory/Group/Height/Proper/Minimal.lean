module

public import GITheory.Group.Height.Proper.Row

@[expose] public section

/-!
# Minimal normality of the inner row

The transitive action forces every nontrivial normal subgroup in the
row to have all the simple images. The same lifting argument also
applies to the derived subgroup of the row. Triviality of the ambient
centralizer gives the stronger containment in every nontrivial normal
subgroup of the ambient group.
-/

namespace GI.Height.Proper.Row

open Subgroup

variable {P I T : Type} [Group P] [Group T] [Finite I]
    [IsSimpleGroup T] [Group.IsPerfect T] {F : Subgroup P} [F.Normal]
    {p : I → F →* T} (r : Row p)

include r

theorem normal_top (D : Subgroup F) [D.Normal] (hd : ∀ i, D.map (p i) = ⊤) :
    D = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := Simple.lift_diagonal p Set.univ Set.finite_univ
    (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun i _ => r.onto i)
    D (fun i _ => hd i) _ (Simple.OnDiagonals.of_element p _ x)
  have hyx : y = x := r.equiv.injective (funext fun i => he i (Set.mem_univ _))
  exact hyx ▸ hy

theorem perfect : Group.IsPerfect F := by
  constructor
  apply r.normal_top
  intro i
  rw [map_commutator_eq,MonoidHom.range_eq_top.mpr (r.onto i),← commutator_def,
    Group.IsPerfect.commutator_eq_top]

variable [Nonempty I]

theorem minimal : MinimalNormal F := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have : Nontrivial F := (r.onto i).nontrivial
  refine ⟨F.nontrivial_iff_ne_bot.mp this,?_⟩
  intro N hn hl
  by_cases hb : N = ⊥
  · exact Or.inl hb
  right
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hb
  obtain ⟨x,hne⟩ := exists_ne (1 : N)
  have hx := x.property
  let y : F := ⟨x,hl hx⟩
  have hs : ∃ i, p i y ≠ 1 := by
    by_contra! he
    exact hne (Subtype.ext (congrArg (fun z : F => z.val) (r.separate y he)))
  obtain ⟨k,hk⟩ := hs
  have hd : N.subgroupOf F = ⊤ := by
    apply r.normal_top
    intro j
    obtain ⟨g,hg⟩ := r.transitive k j
    have hu : (N.subgroupOf F).Normal := inferInstance
    apply (hu.map _ (r.onto j)).eq_bot_or_eq_top.resolve_left
    intro he
    exact hk ((hg y).mp ((Subgroup.map_eq_bot_iff _).mp he
      (show MulAut.conjNormal g y ∈ N.subgroupOf F from hn.conj_mem x hx g)))
  exact le_antisymm hl (subgroupOf_eq_top.mp hd)

theorem contains (hc : centralizer (F : Set P) = ⊥)
    (N : Subgroup P) [N.Normal] (hn : N ≠ ⊥) : F ≤ N := by
  apply r.minimal.inf_eq_bot_or_le.resolve_left
  intro he
  have hz : N ≤ centralizer (F : Set P) := by
    apply commutator_eq_bot_iff_le_centralizer.mp
    apply bot_unique
    exact (commutator_le_inf N F).trans ((inf_comm N F).le.trans he.le)
  exact hn (bot_unique (hz.trans hc.le))

theorem unique (hc : centralizer (F : Set P) = ⊥) (N : Subgroup P) [N.Normal]
    (hn : MinimalNormal N) : F = N :=
  (hn.minimal F inferInstance (r.contains hc N hn.nontrivial)).resolve_left r.minimal.nontrivial

end GI.Height.Proper.Row
