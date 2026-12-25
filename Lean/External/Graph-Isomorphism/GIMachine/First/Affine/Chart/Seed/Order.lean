module

public import GIMachine.First.Affine.Chart.Seed.Enumerate
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Testing the factor order without reading the order of the denominator

After c rounds either the regular orbit is complete or it has more
than c distinct elements. Traversal discards the list on overflow.
On success, its exact length gives the factor order.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Seed

open Formula Image GI.Tables GI.Tables.Fixed

section Size

variable {T : Type} [Group T] [Finite T] [DecidableEq T] (l : List T) (c : ℕ)

theorem regular_size (h : listGroup l = ⊤) :
    ((Numbering.elements l c).length ≤ c ↔ Nat.card T ≤ c) ∧
      ((Numbering.elements l c).length ≤ c → (Numbering.elements l c).length = Nat.card T) := by
  let ρ := Numbering.regular T
  let := Fintype.ofFinite T
  let n := (Sift.reached ρ 1 l c).card
  have eq : (Numbering.elements l c).length = n := (Sift.reached_card ρ 1 l c).symm
  have all (hb : n ≤ c) : n = Fintype.card T := by
    have he : Sift.reached ρ 1 l c = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro g
      have hg : g ∈ listGroup l := h.symm ▸ Subgroup.mem_top _
      have hm : ρ.act 1 g ∈ Sift.reached ρ 1 l c := by
        by_contra hn
        exact (Sift.strict_growth ρ 1 l hg c hn).not_ge hb
      simpa [ρ, Numbering.regular] using hm
    exact (congrArg Finset.card he).trans (Finset.card_univ)
  rw [eq, Nat.card_eq_fintype_card]
  exact ⟨⟨fun hb => (all hb).symm.le.trans hb,
    fun hb => (Finset.card_le_univ _).trans hb⟩, all⟩

variable {d s : ℕ} {H : Type} [Group H] (u : Joint.Section d s H) (w : u.Seed)

def bounded (c : ℕ) : List w.K :=
  letI := w.equality
  limited (sectionAction u w) 1 w.groupGens c c

theorem enough (c : ℕ) : (bounded u w c).length ≠ 0 ↔ w.order ≤ c := by
  let := w.equality
  have : Finite H := Finite.of_injective u.base.action u.base.injective
  change (limited (sectionAction u w) 1 w.groupGens c c).length ≠ 0 ↔ _
  rw [limited_ne, ← List.length_map (sectionProject u w), sectionAction,
    Sift.stages_map, sectionGenerators_map, w.exact_order]
  exact (regular_size _ _ w.generates).1

theorem bounded_size (c : ℕ) (h : w.order ≤ c) : (bounded u w c).length = w.order := by
  let := w.equality
  have : Finite H := Finite.of_injective u.base.action u.base.injective
  have he := (limited_ne (sectionAction u w) 1 w.groupGens c c).mp ((enough u w c).mpr h)
  change (limited (sectionAction u w) 1 w.groupGens c c).length = _
  rw [limited_eq _ _ _ _ _ he, ← List.length_map (sectionProject u w), sectionAction,
    Sift.stages_map, sectionGenerators_map, w.exact_order]
  have size := regular_size w.generators c w.generates
  exact size.2 (size.1.mpr (w.exact_order ▸ h))

end Size

variable {α : Type} {Γ : Context α} {d s cap : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    (u : ∀ i, Joint.Section (d i) (s i) (H i)) (w : ∀ i, (u i).Seed)
    (hn : Num Γ s)
    (hl : PermList Γ (fun i => (u i).relations.map (u i).upperBase.action))
    (hg : PermList Γ (fun i => (w i).gens.map (u i).upperBase.action))
    (hc : Num Γ cap)

section Test

include hn hl hg hc

theorem boundedCount : Num Γ (fun i => (bounded (u i) (w i) (cap i)).length) := by
  let : ∀ i, DecidableEq (w i).T := fun i => (w i).equality
  have hw := limited_word (X := fun i => ↥(w i).T) (G := fun i => ↥(w i).K)
    (fun i => sectionAction (u i) (w i)) (fun _ => 1)
    (fun i => (u i).upperBase.action.comp (w i).K.subtype)
    (fun i => (w i).groupGens) hn hc hc (groupVisible u w hg) (compareImages u w hn hl)
  exact hw.count.congr (fun _ => List.length_map _)

theorem sectionTest :
    Num Γ (fun i => bit ((w i).order ≤ cap i)) := by
  apply (bit_not (bit_isZero (boundedCount u w hn hl hg hc))).congr
  intro i
  exact congrArg bit (propext (enough (u i) (w i) (cap i)))

theorem sectionOrder (hs : ∀ i, (w i).order ≤ cap i) :
    Num Γ (fun i => (w i).order) :=
  (boundedCount u w hn hl hg hc).congr (fun i => bounded_size (u i) (w i) (cap i) (hs i))

end Test

theorem test (a : ℕ) (z : α → Job) (h : Seeded Γ z) :
    Num Γ (fun i => bit ((z i).Small a)) :=
  sectionTest (fun i => (z i).step.context) (fun i => (z i).w) h.data.size
    (relations (fun i => (z i).step.context) h.lower) (givenRoot z h)
    (Cap.fixed_power h.data.scale (Simple.sparseExponent a 0))

theorem order (a : ℕ) (z : α → Job) (h : Seeded Γ z) (hs : ∀ i, (z i).Small a) :
    Num Γ (fun i => (z i).w.order) :=
  sectionOrder (fun i => (z i).step.context) (fun i => (z i).w) h.data.size
    (relations (fun i => (z i).step.context) h.lower) (givenRoot z h)
    (Cap.fixed_power h.data.scale (Simple.sparseExponent a 0)) hs

end GI.RAM.First.Affine.Chart.Seed
