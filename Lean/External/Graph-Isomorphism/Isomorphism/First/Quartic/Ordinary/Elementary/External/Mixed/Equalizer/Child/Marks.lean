module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Law

@[expose] public section

/-!
# Recovering the ordered marks and inherited bound

The index word is sufficient to read the new prefix length and
to select the retained anchors from the old prefix. The same
visible upper bound still applies after restriction.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

theorem mark_list {G S X P : Type} [Group G] [Group S] [Fintype X] [DecidableEq X]
    {w : S →* Wreath G X} (d : Tables.Subset.Domain X) (R : Domain w P)
    {b : ℕ} (v : P ≃ Fin b) :
    Codec.nat.put (Fintype.card X) ++
      (List.ofFn (fun l => Codec.nat.put (mark d R v l).val)).flatten =
      Codec.nat.list.put (ranks d R v) := by
  unfold ranks
  rw [← Ordered.listing,List.ofFn_eq_map]
  simp only [Codec.list,List.length_map,List.length_finRange,List.map_map,List.flatMap_def]
  rfl

open GI.Position.Batches.Mixed (Presentation Node)

universe v s t

variable {α β : Type} {Γ : Formula.Context α} {G X L P : α → Type} {ι : α → Type v}
    [∀ i, Group (G i)] [∀ i, Group (L i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, DecidableEq (ι i)] {k b : α → ℕ}
    {A : ∀ i, GI.Position.Batches.Mixed.Layout (G i) (X i) (ι i)}
    {η : ∀ i, L i →* (A i).ambient}
    {R : ∀ i, Presentation (A i) (η i) (P i) (k i)}
    {v : ∀ i, P i ≃ Fin (b i)}

open WreathAction

variable [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (G i)]
    [∀ i, Finite (L i)] (h : Exposed Γ R v)
    (p : ∀ i, Tables.Roster ((subsets (A i).action).comap (η i))) (j : ∀ i, (p i).Index)
    (bits : Word Γ (fun i => Child.retained (R i) (p i) (j i)))

namespace Exposed

include h bits

theorem slots : Slots Γ (fun i => Child.embed (R i) (p i) (j i)) :=
  Slots.ofWord h.count (bits.congr fun _ => (Child.code _ _ _).symm)

theorem child : Exposed Γ (fun i => (R i).child (p i) (j i)) v := by
  have H := h.slots p j bits
  refine ⟨H.count,h.width,?_,?_⟩
  · obtain ⟨B,hB,hb⟩ := h.budget
    refine ⟨B,hB,fun i => le_trans (Nat.pow_le_pow_right (by decide) ?_) (hb i)⟩
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  · let n := fun i => Fintype.card ((A i).kept ((p i).atRow (j i)))
    let f := fun i => Child.embed (R i) (p i) (j i)
    let D := fun i => (R i).child (p i) (j i)
    have hx := (H.liftFin n).image (j := Sigma.snd) (Num.finIndex Γ n)
    have hm := read (fun z : Σ i, Fin (n i) => (R z.1).positionsDomain)
      (fun z => (R z.1).domain) (fun z => v z.1) (fun z => f z.1 z.2) hx
      (h.marks.liftFin n)
    have table := Word.tabulateFin H.count (f := fun i l => Codec.nat.put
      (mark (D i).positionsDomain (D i).domain (v i) l).val)
      (hm.put.congr fun z => by unfold f D; rw [Child.anchor])
    exact (H.count.put.append table).congr fun _ => mark_list _ _ _

end Exposed
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

