module

public import Isomorphism.First.Quartic.Projection.Number
public import GIReduce.Bound.Small.Listing
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-!
# Listing local quotient elements with a cap

The traversal stores representatives in the given cover, comparing
them by membership in the denominator. The projected list has exactly
the prescribed regular action order. A missing point implies strict
growth during all earlier stages, so a capped traversal also decides
whether the listing can be afforded.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First First.Image GI.Tables.Fixed

section Quotient

variable {d : ℕ} (J : TopBase d)

def quotientAction := (Numbering.regular J.cover.denote).comap J.cover.project

def lifts : List J.cover.group :=
  letI := J.eqDenote
  Sift.stages (quotientAction J) 1 J.cover.generators J.order

theorem lifts_project : (lifts J).map J.cover.project = J.listing := by
  let _ := J.eqDenote
  exact Sift.stages_map (Numbering.regular J.cover.denote) 1
    J.cover.project J.cover.generators J.order

theorem lifts_length : (lifts J).length = J.order := by
  rw [← List.length_map (f := J.cover.project), lifts_project, J.length]

theorem quotient_same (g h : J.cover.group) :
    (quotientAction J).act 1 g = (quotientAction J).act 1 h ↔
      g * h⁻¹ ∈ listGroup J.cover.relations := by
  change 1 * J.cover.project g = 1 * J.cover.project h ↔ _
  rw [one_mul, one_mul, J.cover.project_eq_iff, J.cover.denominator_generated]

theorem measured (B : ℕ) :
    letI := J.eqDenote
    let l := Sift.stages (quotientAction J) 1 J.cover.generators B
    (l.length ≤ B ↔ J.order ≤ B) ∧ l.length ≤ J.order ∧
      (l.length ≤ B → J.order ≤ l.length) := by
  let _ := J.eqDenote
  let _ := J.enumeration
  let l := Sift.stages (quotientAction J) 1 J.cover.generators B
  have len : (Sift.reached (quotientAction J) 1 J.cover.generators B).card = l.length :=
    Sift.reached_card _ _ _ _
  have bound : l.length ≤ J.order := by
    rw [J.order_eq, ← len]
    exact Finset.card_le_univ _ |>.trans_eq (Nat.card_eq_fintype_card.symm)
  have full (h : l.length ≤ B) : J.order ≤ l.length := by
    have cover : J.listing ⊆ l.map J.cover.project := by
      intro y _
      obtain ⟨g, rfl⟩ := J.cover.project_surjective y
      have hg : g ∈ listGroup J.cover.generators := by rw [J.cover.generated]; exact Subgroup.mem_top _
      have hm : (quotientAction J).act 1 g ∈ Sift.reached (quotientAction J) 1 J.cover.generators B :=
        Classical.byContradiction fun miss => h.not_gt ((Sift.strict_growth _ _ _ hg _ miss).trans_eq len)
      obtain ⟨u, hu, eq⟩ := (Sift.mem_reached _ _ _).mp hm
      change 1 * J.cover.project u = 1 * J.cover.project g at eq
      exact List.mem_map.mpr ⟨u, hu, mul_left_cancel eq⟩
    have hu := (J.distinct.subperm cover).length_le
    rwa [J.length, List.length_map] at hu
  exact ⟨⟨fun h => (full h).trans h, bound.trans⟩, bound, full⟩

end Quotient

section Visible

variable {α : Type} {Γ : Context α} {d B : α → ℕ} {J : ∀ a, TopBase (d a)}
    {t : ∀ a, TopQuestion (d a)}

theorem subgroup_test {G : α → Type} [∀ a, Group (G a)] {n : α → ℕ}
    (φ : ∀ a, G a →* Perm (n a)) (inj : ∀ a, Function.Injective (φ a))
    (l : ∀ a, List (G a)) (hn : Num Γ n)
    (hl : PermList Γ (fun a => (l a).map (φ a))) (g h : ∀ a, G a)
    (hg : Scan.Table Γ (fun a => φ a (g a))) (hh : Scan.Table Γ (fun a => φ a (h a))) :
    Num Γ (fun a => bit (g a * (h a)⁻¹ ∈ listGroup (l a))) := by
  apply (hl.member (hg.mul (hh.inv hn) hn) hn).congr
  intro a
  rw [← map_inv, ← map_mul, listGroup_map, Subgroup.mem_map_iff_mem (inj a)]

variable (hn : Num Γ (fun a => (J a).degree))
    (hg : PermList Γ (fun a => (J a).cover.generators.map (J a).cover.group.subtype))
    (hr : PermList Γ (fun a => (J a).cover.relations.map (J a).cover.group.subtype))
    (hb : Num Γ B)

include hn hr in
theorem quotient_matches :
    First.Affine.Chart.Seed.Matches Γ (fun a => quotientAction (J a)) (fun _ => 1)
      (fun a => (J a).cover.group.subtype) := by
  intro β Δ e r he g h hu hv
  apply (subgroup_test (fun b => (J (e b)).cover.group.subtype)
    (fun b => (J (e b)).cover.group.subtype_injective)
    (fun b => (J (e b)).cover.relations) (hn.pull e r he) (Word.pull hr e r he) g h hu hv).congr
  intro b
  rw [quotient_same]

include hn hg hr hb in
theorem count_order :
    Num Γ (fun a => if (J a).order ≤ B a then (J a).order else 0) := by
  let _ : ∀ a, DecidableEq (J a).cover.denote := fun a => (J a).eqDenote
  have u := First.Affine.Chart.Seed.limited_word (fun a => quotientAction (J a))
    (fun _ => 1) (fun a => (J a).cover.group.subtype) (fun a => (J a).cover.generators)
    hn hb hb hg (quotient_matches (J := J) hn hr)
  apply u.count.congr
  intro a
  obtain ⟨iff, hi, lo⟩ := measured (J a) (B a)
  rw [List.length_map, First.Affine.Chart.Seed.limited, First.Affine.Chart.Seed.trim]
  by_cases h : (J a).order ≤ B a
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge (iff.mpr h))]
    exact le_antisymm hi (lo (iff.mpr h))
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge (mt iff.mp h))]
    rfl

include hn hg hr hb in
theorem order_test : Num Γ (fun a => bit ((J a).order ≤ B a)) := by
  apply (bit_not (bit_isZero (count_order (J := J) hn hg hr hb))).congr
  intro a
  have h : 0 < (J a).order := by rw [TopBase.order_eq]; exact Nat.card_pos
  split
  · exact (bit_true h.ne').trans (bit_true ‹_›).symm
  · exact (bit_false (not_not.mpr rfl)).trans (bit_false ‹_›).symm

theorem order_num (p : ShortRead.Packet Γ (fun a => (t a).packet)) (hb : Num Γ B)
    (hord : ∀ a, (t a).J.order ≤ B a) : Num Γ (fun a => (t a).J.order) :=
  (count_order (J := fun a => (t a).J) p.degree p.gens p.rels hb).congr
    fun a => ite_eq_left (hord a)

theorem lifts_list (p : ShortRead.Packet Γ (fun a => (t a).packet))
    (ho : Num Γ (fun a => (t a).J.order)) :
    PermList Γ (fun a => (lifts (t a).J).map (t a).J.cover.group.subtype) := by
  let _ : ∀ a, DecidableEq (t a).J.cover.denote := fun a => (t a).J.eqDenote
  exact First.Affine.Chart.Seed.stages (fun a => quotientAction (t a).J)
    (fun _ => 1) (fun a => (t a).J.cover.group.subtype) (fun a => (t a).J.cover.generators)
    p.degree ho p.gens (fun a => (lifts_length (t a).J).le)
    (quotient_matches (J := fun a => (t a).J) p.degree p.rels)

end Visible
end GI.RAM.QuarticProjection
