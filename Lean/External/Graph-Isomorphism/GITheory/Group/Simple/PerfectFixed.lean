module

public import GITheory.Group.Simple.LineGrowth
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-!
# Letters fixed by all perfect subgroups of a pointwise stabilizer

This fixed set is monotone with no restriction on the number of
letters. If the stabilizer maps onto a nonabelian simple group then
the fixed set is proper. A perfect subgroup fixing two letters of an
invariant line of size at most six fixes the entire line, because its
remaining action has solvable image.
-/

namespace GI.RightAction

open Simple
open scoped Classical

variable {G X T : Type*} [Group G] [Group T] (ρ : RightAction G X)

theorem perfect_small (L : Subgroup G) [Group.IsPerfect L] (s : Finset X)
    (hs : s.card ≤ 4) (hst : ∀ x ∈ s, ∀ g ∈ L, ρ.act x g ∈ s) :
    ∀ x ∈ s, L ≤ ρ.stabilizer x := by
  let σ : RightAction L s := {
    act := fun x g => ⟨ρ.act x.val g.val,hst _ x.property _ g.property⟩
    act_one := fun _ => Subtype.ext (ρ.act_one _)
    act_mul := fun _ _ _ => Subtype.ext (ρ.act_mul _ _ _) }
  have : Group.IsSolvable (Equiv.Perm s) :=
    Equiv.Perm.isSolvable (by rw [Nat.card_eq_fintype_card,Fintype.card_coe]; exact hs)
  have hp := Group.IsPerfect.range σ.toPerm
  have hsub : Subsingleton σ.toPerm.range := by
    by_contra! hn
    exact Group.IsPerfect.not_isSolvable σ.toPerm.range inferInstance
  intro x hx g hg
  have he : σ.toPerm.rangeRestrict ⟨g,hg⟩ = 1 := Subsingleton.elim _ _
  have hk : (⟨g,hg⟩ : L) ∈ σ.toPerm.ker := MonoidHom.mem_ker.mpr (congrArg Subtype.val he)
  exact congrArg Subtype.val ((σ.ker_iff_fixed _).mp hk ⟨x,hx⟩)

variable [Fintype X]

noncomputable def forced (s : Finset X) : Finset X :=
  Finset.univ.filter fun x =>
    ∀ L : Subgroup G, Group.IsPerfect L → L ≤ ρ.atPoints s → L ≤ ρ.stabilizer x

theorem mem_forced {s : Finset X} {x : X} :
    x ∈ ρ.forced s ↔
      ∀ L : Subgroup G, Group.IsPerfect L → L ≤ ρ.atPoints s → L ≤ ρ.stabilizer x := by
  unfold forced
  simp

theorem forced_mono {s t : Finset X} (hle : s ⊆ t) : ρ.forced s ⊆ ρ.forced t := by
  intro x hx
  exact (ρ.mem_forced).mpr (fun L hp h => (ρ.mem_forced).mp hx L hp (h.trans (ρ.atPoints_anti hle)))

theorem self_forced (s : Finset X) : s ⊆ ρ.forced s := by
  intro x hx
  apply ρ.mem_forced.mpr
  intro L _ h g hg
  exact (ρ.mem_atPoints _ _).mp (h hg) x hx

namespace Covers

variable {ρ} [Finite G] [Group.IsPerfect T] {p : G →* T} {k : ℕ}
    (h : ρ.Covers p (k+1)) {s : Finset X}

include h

theorem forced_proper [IsSimpleGroup T] (hs : s.card ≤ k+1)
    (hf : Function.Injective ρ.toPerm) : ρ.forced s ≠ Finset.univ := by
  have ha := h s hs
  have hsur : Function.Surjective (p.comp (ρ.atPoints s).subtype) := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range,ha]
  obtain ⟨L⟩ := Position.exists_lift hsur
  have hperf : Group.IsPerfect (ρ.pointLift p s) := by
    rw [pointLift, coreLift.of_lift L]
    have := L.perfect
    exact Group.IsPerfect.map _
  intro he
  apply h.selected_proper hs hf
  apply Finset.eq_univ_of_forall
  intro x
  have hx : x ∈ ρ.forced s := he.symm ▸ Finset.mem_univ x
  exact (ρ.mem_selected p).mpr ((ρ.mem_forced).mp hx _ hperf (coreLift.spec ha).1)

theorem forced_closed [DecidableEq X] (hk : 1 ≤ k)
    (hw : ∀ a b : X, a ≠ b → (ρ.line p a b).card ≤ 6) (s : Finset X) :
    ρ.LineClosed p (ρ.forced s) := by
  intro a ha b hb hab y hy
  apply ρ.mem_forced.mpr
  intro L hperf hle
  have hfix (x) (hx : x ∈ ρ.forced s) : L ≤ ρ.stabilizer x :=
    (ρ.mem_forced).mp hx _ hperf hle
  let t := ({a,b} : Finset X)
  have ht : t ⊆ ρ.forced s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  by_cases hyt : y ∈ t
  · exact hfix _ (ht hyt)
  let r := ρ.line p a b \ t
  have ht' : t.card = 2 := Finset.card_pair hab
  have hr : r.card ≤ 4 := by
    rw [show r = _ from rfl, Finset.card_sdiff_of_subset
      (show t ⊆ ρ.line p a b from h.self_selected (by omega)),ht']
    have := hw _ _ hab
    omega
  apply ρ.perfect_small L r hr _ y (Finset.mem_sdiff.mpr ⟨hy,hyt⟩)
  intro z hz g hg
  obtain ⟨hzl,hzt⟩ := Finset.mem_sdiff.mp hz
  have hfix' (x) (hx : x ∈ t) : ρ.act x g = x := hfix _ (ht hx) hg
  have he : t.image (ρ.actEquiv g) = t :=
    Finset.image_congr (g := id) hfix' |>.trans Finset.image_id
  refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
  · have hm := h.equivariant t (by omega) g z
    rw [he] at hm
    exact (ρ.mem_selected p).mpr (hm.mpr ((ρ.mem_selected p).mp hzl))
  · intro ht''
    have heq := (ρ.actEquiv g).injective (show ρ.actEquiv g (ρ.act z g) = ρ.actEquiv g z
      from hfix' _ ht'')
    exact hzt (heq ▸ ht'')

end Covers

end GI.RightAction
