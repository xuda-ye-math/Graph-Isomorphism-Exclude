module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Read

@[expose] public section

/-!
# Motions of a local singleton and a transposition of equal-colored positions
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

theorem Access.single (h : Access Γ x) (z : ∀ i, (x i).X)
    (c : ∀ i, (x i).Y.locals ((x i).Y.color (z i)))
    (hz : Site Γ x z) (hc : Entry Γ x z (fun i => (c i).val)) :
    Motion Γ x (fun i => (x i).Y.single (z i) (c i)) where
  outer _ _ ha := ha
  base := by
    intro β Δ e inc a ha
    apply locate
    · have get := (rank hc (fun i => distinct (x i) (z i))).weaken inc
      have empty := rank (h.unit inc a ha) (fun j => distinct (x (e j)) (a j))
      have test := sameSite (x := x ∘ e) ha (hz.weaken inc)
      apply (test.iteEq (Num.const _ 1) get empty).congr
      intro j
      change _ = (values (x (e j)) (a j)).idxOf
        (Pi.mulSingle (M := fun _ => (x (e j)).G) (z (e j)) (c (e j)).val (a j))
      simp only [bit_eq,Function.comp_apply]
      by_cases he : a j = z (e j)
      · rw [ite_eq_left he,he,Pi.mulSingle_eq_same]
      rw [ite_eq_right he,Pi.mulSingle_eq_of_ne he]
    · intro j
      exact List.mem_map.mpr ⟨⟨_,(x (e j)).Y.local_mem ((x (e j)).Y.single (z (e j)) (c (e j))) (a j)⟩,(x (e j)).D.full _ _,rfl⟩

theorem exchange (a b z : ∀ i, (x i).X) (ha : Site Γ x a)
    (hb : Site Γ x b) (hz : Site Γ x z) :
    Site Γ x (fun i => Equiv.swap (a i) (b i) (z i)) := by
  have l := sameSite hz ha
  have r := sameSite hz hb
  apply site.mpr
  apply (l.iteEq (Num.const _ 1) (site.mp hb)
    (r.iteEq (Num.const _ 1) (site.mp ha) (site.mp hz))).congr
  intro i
  simp only [bit_eq,Equiv.swap_apply_def]
  split_ifs <;> rfl

abbrev line (x : Cell) (z : x.X) := x.Y.fiber (x.Y.color z)

abbrev switch (x : Cell) (z : x.X) (h : ¬ x.Y.letter (x.Y.color z))
    (a b : line x z) :=
  x.Y.freeAt (x.Y.color z) h (Equiv.swap a b)

theorem switched (x : Cell) (z : x.X) (h : ¬ x.Y.letter (x.Y.color z))
    (a b : line x z) :
    (switch x z h a b).val.outer = Equiv.swap a.val b.val :=
  Equiv.Perm.ofSubtype_swap_eq a b

theorem Access.transposition (h : Access Γ x) (z : ∀ i, (x i).X)
    (hn : ∀ i, ¬ (x i).Y.letter ((x i).Y.color (z i)))
    (a b : ∀ i, line (x i) (z i))
    (ha : Site Γ x (fun i => (a i).val)) (hb : Site Γ x (fun i => (b i).val)) :
    Motion Γ x (fun i => switch (x i) (z i) (hn i) (a i) (b i)) where
  outer := by
    intro β Δ e inc t ht
    simp only [switched]
    exact exchange _ _ _ (ha.weaken inc) (hb.weaken inc) ht
  base inc t ht := h.unit inc t ht

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
