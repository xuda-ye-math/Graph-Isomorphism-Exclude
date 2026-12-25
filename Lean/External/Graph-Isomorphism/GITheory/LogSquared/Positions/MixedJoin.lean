module

public import GITheory.LogSquared.Positions.MixedResidual
public import GITheory.LogSquared.Positions.Join

@[expose] public section

/-!
# The join with light support and heavy frames controls every larger denominator
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open Named Movement Module GI.Position GI.Position.WreathAction
variable {G I D X U : Type} [Group G] [Group U] [Fintype I] [Fintype D] [Fintype X]
    (A : Named G I) (L : Named G D) (f : G →* Wreath U X) {s r : ℕ}

def join (r s : ℕ) : Subgroup G :=
  ⨆ H : Subgroup G, ⨆ (_ : A.eligible r H), ⨆ (_ : support f H ≤ limit r s), H

theorem into_join {H : Subgroup G} (h : A.eligible r H) (he : support f H ≤ limit r s) :
    H ≤ join A f r s :=
  le_iSup_of_le H (le_iSup_of_le h (le_iSup_of_le he le_rfl))

instance normal (r s : ℕ) : (join A f r s).Normal := by
  constructor
  intro x hx g
  let u := (MulAut.conj g).toMonoidHom
  have he : (join A f r s).map u ≤ join A f r s := by
    simp only [join,Subgroup.map_iSup]
    refine iSup_le fun H => iSup_le fun h => iSup_le fun he => ?_
    have := h.1
    apply into_join A f ⟨Group.IsPerfect.map _,?_⟩ ((Slots.conj_size (slots f) g H).trans he)
    have hh := h.2
    simpa only [movement,u,conj_eq] using hh
  exact he (mem_map_of_mem u hx)

variable [Finite G] {Q : Type} [Group Q] [Finite Q] {q : G →* Q}
    [∀ i, Finite (A.E i)] [∀ i, Finite (L.E i)] (main : CFSG)
    (hr : 1 < r) (hs : 0 < s) (hw : ∀ i, A.width i ≤ r) (h : Control L f s)
include main hr hs hw h

theorem quotient (hq : Surjective q) (hk : join A f r s ≤ q.ker) (u : CompositionChain Q) :
    u.beta ≤ 2^(bill A L X) := by
  obtain ⟨F,hF,hk'⟩ := small_cover hq
  have : ∀ i, Finite ((A.onGroup F.subtype).E i) := fun i => inferInstanceAs (Finite (A.E i))
  have : ∀ i, Finite ((L.onGroup F.subtype).E i) := fun i => inferInstanceAs (Finite (L.E i))
  obtain ⟨v⟩ := CompositionChain.exists_for F
  rw [← Supplement.beta (q.comp F.subtype) hF v u]
  refine beta (A.onGroup F.subtype) (L.onGroup F.subtype) (f.comp F.subtype) hr hs
    (Control.subgroup L f h F) ?_ main hw v
  intro H hH hn
  rw [support_map]
  by_contra! he
  have ha : A.movement (H.map F.subtype) ≤ 4*r := by
    simp only [movement,along]
    exact he.1.le.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hi := (into_join A f ⟨Group.IsPerfect.map _,ha⟩ he.2).trans hk
  have hl : H ≤ (q.comp F.subtype).ker := fun _ hx => hi (mem_map_of_mem _ hx)
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hn
  exact Group.IsPerfect.not_isSolvable H
    (Group.isSolvable_of_isSolvable_injective (inclusion_injective hl))

end Mixed

end GI.LogSquared.Positions
end

