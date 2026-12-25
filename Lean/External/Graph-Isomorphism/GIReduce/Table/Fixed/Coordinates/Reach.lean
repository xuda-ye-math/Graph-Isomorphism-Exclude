module

public import GIReduce.Table.Fixed.Coordinates.Conjugates
public import GITheory.Table.Fixed.Coordinates.Bundle

@[expose] public section

/-!
# The complete orbit of one simple factor

The proof of the orbit bound uses an arbitrary abstract splitting.
The representatives themselves are computed from the given factor,
the ambient generators and the faithful degree.
-/

namespace GI.Tables.Fixed.Joint.Section.Seed

open GI.MinimalNormal

variable {H : Type} [Group H] {s d : ℕ} {x : Section d s H} (w : x.Seed)

theorem covers :
    w.reps.length ≤ s ^ 2 ∧ ∀ g, ∃ r ∈ w.reps, w.moved r = w.moved g := by
  have : Finite H := Finite.of_injective x.base.action x.base.injective
  have hm := x.factor.chief.section_minimal
  obtain ⟨T,_,_,_,_,ι,_,_,⟨e⟩⟩ := hm.power x.nonabelian
  have hb := card_le_degree_pow x.permutation x.faithful
  rw [Nat.card_fin,← Nat.pow_two] at hb
  have ht := (Nat.card_le_card_of_surjective x.project x.onto).trans hb
  have hs := (factor_count e).trans ((Nat.log_mono_right ht).trans (Nat.log_pow (by decide) _).le)
  have ho (i : ι) : ∃ g, factorAt e i = w.moved g := by
    obtain ⟨hn,hk⟩ := (factorAt_iff e _).mp ⟨i,rfl⟩
    obtain ⟨k,hk⟩ := hm.conjugate_factor x.nonabelian w.minimal hk
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective x.B k⁻¹
    refine ⟨g,?_⟩
    rw [moved_eq,shift,hg,inv_inv]
    exact hk.symm
  have hc (g : H) : ∃ i, factorAt e i = w.moved g :=
    (factorAt_iff e _).mpr ⟨inferInstance,w.moved_minimal g⟩
  have he := OrbitTest.complete x.shifts w.T w.test x.base.gens (s ^ 2) (factorAt e) hs ho hc
  exact ⟨he.1.trans hs,fun g => he.2 g (x.base.generated.symm ▸ Subgroup.mem_top _)⟩

abbrev Index := Fin w.reps.length

abbrev pos (i : w.Index) := w.reps.get i

theorem unique : Function.Injective (fun i : w.Index => w.moved (w.pos i)) := by
  intro i j h
  exact (List.Nodup.of_map w.moved w.distinct).injective_get
    (List.inj_on_of_nodup_map w.distinct (w.reps.get_mem i) (w.reps.get_mem j) h)

def insert (i : w.Index) : w.T →* x.S :=
  (x.shift (w.pos i)).toMonoidHom.comp w.T.subtype

theorem range (i : w.Index) : (w.insert i).range = w.moved (w.pos i) := by
  rw [insert,MonoidHom.range_comp,Subgroup.subtype_range]
  rfl

theorem span (D : Subgroup x.S) (h : ∀ i, (w.insert i).range ≤ D) : D = ⊤ := by
  apply Component.spans_conjugates w.v w.spans
  intro k
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective x.B k⁻¹
  obtain ⟨r,hr,he⟩ := w.covers.2 g
  obtain ⟨i,rfl⟩ := List.get_of_mem hr
  have ht := h i
  rw [w.range,show w.moved (w.pos i) = w.moved g from he] at ht
  have hx := w.shifted_mem g
  rw [shift,hg,inv_inv] at hx
  exact ht hx

def bundle : Bundle x.S w.T w.reps.length where
  inc := w.insert
  mono i := (x.shift (w.pos i)).injective.comp w.T.subtype_injective
  commute := by
    intro i j hij y z
    have hne : w.moved (w.pos i) ≠ w.moved (w.pos j) := fun he => hij (w.unique he)
    have hc := (w.moved_minimal _).distinct_centralize (w.moved_minimal _) hne
    have hy : w.insert i y ∈ w.moved (w.pos i) := by rw [← w.range]; exact ⟨_,rfl⟩
    have hz : w.insert j z ∈ w.moved (w.pos j) := by rw [← w.range]; exact ⟨_,rfl⟩
    exact (Subgroup.mem_centralizer_iff.mp (hc hy) _ hz).symm
  span := w.span

end GI.Tables.Fixed.Joint.Section.Seed
