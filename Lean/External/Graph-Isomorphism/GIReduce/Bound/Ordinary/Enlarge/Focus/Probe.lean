module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Mark

@[expose] public section

/-!
# A matching problem on a marked row stabilizer

The top of the matching problem records the ordinary action and
the two short letter actions. Matching only requires that their
common kernel fix the requested fiber.
-/

namespace GI.Faithful.Linked.Input

open GI.Faithful.Ordinary MovingRows

variable {G Q B : Type} [Group G] [Group Q] {d m s k n a : ℕ}
    (t : Input d m s k n G Q) (i : Fin k)

structure Probe (a : ℕ) (B : Type) where
  bounded : GammaHat d G
  b : ℕ
  r : ℕ
  base : b ≤ s
  size : r ≤ 4*n
  small : r ≤ 4*a
  ordinary : t.S.isotropy i →* Perm b
  localAction : t.S.isotropy i →* Perm r
  bound : Nat.clog 2 (Nat.card ordinary.range) ≤ Nat.clog 2 (Nat.card B)
  fixes : ∀ g, ordinary g = 1 → localAction g = 1 →
    ∀ x ∈ t.S.fiber i, t.S.points.act x g.val = x

namespace Probe

variable {t i} (D : t.Probe i a B) (z : G)

def problem : Matching.Problem d m (D.b+D.r) n (t.S.isotropy i) where
  cover := t.cover.comp (t.S.isotropy i).subtype
  faithful := t.faithful.comp (t.S.isotropy i).subtype_injective
  top := pair D.ordinary D.localAction
  bounded := GammaHat.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    (D.bounded.subgroup _)
  coset := ⟨t.subgroupGens i,1⟩
  action := t.S.focused i
  source := t.S.masked t.source i
  target := t.S.shifted t.target i z

theorem width : (D.problem z).width ≤ t.width^3 := by
  have hh : t.width ≤ t.width^3 := Nat.le_self_pow (by decide) _
  obtain ⟨hm,hs,_,hn,_⟩ := t.dimensions
  apply Matching.Problem.width_le _ (t.large.trans hh) (hm.trans hh) _ (hn.trans hh)
    (t.subgroupGens_length i)
  have hl := D.size
  have ha := D.base
  have hd := t.large
  have h : D.b + D.r + 1 ≤ 5 * t.width := by omega
  exact h.trans (Tables.Size.up t.minWidth
    (Tables.Size.mul (Tables.Size.one (show 5 ≤ t.width by omega)) (Tables.Size.one le_rfl))
    (by decide))

theorem kernel (g : (D.problem z).L) :
    (D.problem z).projection g = 1 ↔ D.ordinary g.val = 1 ∧ D.localAction g.val = 1 := by
  rw [← pair_ker]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem uniform : (D.problem z).Uniform := by
  intro g hg
  obtain ⟨ho,hl⟩ := (D.kernel z g).mp hg
  have hf := (t.S.focused_ker i g.val).mpr (D.fixes _ ho hl)
  exact fun y => congrArg (D.problem z).source
    (((t.S.focused i).ker_iff_fixed g.val).mp hf y).symm

theorem whole (g : t.S.isotropy i) : g ∈ (D.problem z).coset.solutions := by
  change g * (1 : t.S.isotropy i)⁻¹ ∈ listGroup (t.subgroupGens i)
  rw [t.subgroupGens_eq]
  exact Subgroup.mem_top _

def fit : Fit (D.problem z).numbered a B :=
  descend _ (D.problem z).projection (D.problem z).pick (D.problem z).pick_spec
    (D.ordinary.comp (D.problem z).L.subtype) (D.localAction.comp (D.problem z).L.subtype)
    (D.kernel z) (Nat.le_add_right _ _) (Nat.le_add_left _ _) D.small
    ((image_le D.ordinary _).trans D.bound)

end Probe
end GI.Faithful.Linked.Input
