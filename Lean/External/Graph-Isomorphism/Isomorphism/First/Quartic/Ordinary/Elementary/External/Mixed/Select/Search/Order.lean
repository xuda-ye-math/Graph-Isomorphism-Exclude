module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Search.Label
public import GIMachine.First.Affine.Chart.Seed.Order

@[expose] public section

/-!
# Deciding the primitive order comparison by capped traversal

The primitive order may be much larger than the available budget.
The comparison uses just the success of a capped regular orbit, and
only its successful branch subsequently lists the image.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

open GI.Tables.Fixed

namespace Bounded

variable {α : Type} {Γ : Formula.Context α} {G H : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    {u : ∀ i, G i →* Perm (n i)} {f : ∀ i, G i →* H i}
variable [∀ i, Finite (G i)] [∀ i, DecidableEq (H i)] {cap : α → ℕ}

theorem card_test (s : ∀ i, List (G i)) (gen : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ n) (hb : Num Γ cap) (hs : PermList Γ (fun i => (s i).map (u i)))
    (cmp : Compares Γ u f) :
    Num Γ (fun i => bit (Nat.card (f i).range ≤ cap i)) := by
  let p := fun i => (f i).rangeRestrict
  let σ := fun i => (Numbering.regular (f i).range).comap (p i)
  have hm : Seed.Matches Γ σ (fun _ => 1) u := by
    intro β Δ e r he g k hg hk
    apply (cmp e r he g k hg hk).congr
    intro z
    change _ = bit (1 * p (e z) (g z) = 1 * p (e z) (k z))
    rw [one_mul,one_mul]
    exact congrArg bit (propext ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
  have hw := Seed.limited_word σ (fun _ => 1) u s hn hb hb hs hm
  apply (bit_not (bit_isZero hw.count)).congr
  intro i
  let _ : Finite (f i).range := Finite.of_surjective _ (f i).rangeRestrict_surjective
  have hg : listGroup ((s i).map (p i)) = ⊤ := by
    rw [listGroup_map,gen,Subgroup.map_top_of_surjective _ (f i).rangeRestrict_surjective]
  simp only [List.length_map,Seed.limited_ne]
  apply congrArg bit
  apply propext
  rw [← List.length_map (p i),show σ i = _ from rfl,Sift.stages_map]
  exact (Seed.regular_size _ _ hg).1

end Bounded

variable {α β : Type} {Γ : Formula.Context α} {t : α → Track}

namespace Observed

variable (h : Observed Γ t)
include h

theorem compares :
    Bounded.Compares Γ (fun i => (t i).p.jact) (fun i => (t i).τ.toPerm) :=
  Bounded.compares_of_convert (fun i => (t i).B.number.permCongrHom.toMonoidHom)
    (fun i => (t i).B.number.permCongrHom.injective) h.blocks.convert h.blocks.size

theorem order :
    Num Γ (fun i => bit (Selection.imageOrder (t i).τ (t i).ys (t i).p.rows ≤ (t i).p.a.cap)) := by
  apply (Bounded.card_test (f := fun i => (t i).τ.toPerm) (fun i => (t i).p.rows) (fun _ => internal_generated _)
    h.known.scene.degree h.known.scene.cap h.known.internal_terminal h.compares).congr
  intro i
  rw [Selection.imageOrder_eq _ _ (t i).cover _ (internal_generated _)]

end Observed
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

