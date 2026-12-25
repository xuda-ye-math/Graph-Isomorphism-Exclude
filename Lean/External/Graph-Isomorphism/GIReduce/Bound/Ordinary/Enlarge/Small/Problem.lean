module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Focus

@[expose] public section

/-!
# Entry problems with the two-row top

Keep the original point domain, colors, transporter and row
stabilizer. Replace the top by the controlling permutation. Its
kernel fixes the entire masked string, which is the condition
needed to recover all solutions of the projected table.
-/

namespace GI.Faithful.Linked.Input.Focus

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} {t : Input d m s k n G Q}
    (D : t.Focus a)

variable (i : Fin k) (z : G)

def problem : Matching.Problem d m (D.degree i) n (t.S.isotropy i) where
  cover := t.cover.comp (t.S.isotropy i).subtype
  faithful := t.faithful.comp (t.S.isotropy i).subtype_injective
  top := (D.action i).comp (t.S.isotropy i).subtype
  bounded := GammaHat.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    (D.classBound.subgroup _)
  coset := ⟨t.subgroupGens i,1⟩
  action := t.S.focused i
  source := t.S.masked t.source i
  target := t.S.shifted t.target i z

theorem width : (D.problem i z).width ≤ t.width^3 := by
  have hh : t.width ≤ t.width^3 := Nat.le_self_pow (by decide) _
  obtain ⟨hm,_,_,hn,_⟩ := t.dimensions
  apply Matching.Problem.width_le _ (t.large.trans hh) (hm.trans hh) _ (hn.trans hh)
    (t.subgroupGens_length i)
  have hl := D.size i
  have hd := t.large
  have h : D.degree i + 1 ≤ 4 * t.width := by omega
  exact h.trans (Tables.Size.up t.minWidth
    (Tables.Size.mul (Tables.Size.one (show 4 ≤ t.width by omega)) (Tables.Size.one le_rfl))
    (by decide))

theorem uniform : (D.problem i z).Uniform := by
  intro g hg
  have h : D.action i g.val.val = 1 :=
    congrArg Subtype.val (show (D.problem i z).projection g = 1 from hg)
  have hf := (t.S.focused_ker i g.val).mpr (D.fixes i _ h)
  exact fun y => congrArg (D.problem i z).source
    (((t.S.focused i).ker_iff_fixed g.val).mp hf y).symm

theorem whole (g : t.S.isotropy i) : g ∈ (D.problem i z).coset.solutions := by
  change g * (1 : t.S.isotropy i)⁻¹ ∈ listGroup (t.subgroupGens i)
  rw [t.subgroupGens_eq]
  exact Subgroup.mem_top _

def entrySplit : Split (D.problem i z).numbered :=
  Split.allLocal _ (D.problem i z).numbered.action (D.problem i z).numbered.injective le_rfl

theorem entry_log : Nat.clog 2 (Nat.card (D.entrySplit i z).top.range) = 0 :=
  Split.allLocal_log _ _ _ _

theorem entry_size : (D.entrySplit i z).t ≤ 4*a := D.row i

end GI.Faithful.Linked.Input.Focus
