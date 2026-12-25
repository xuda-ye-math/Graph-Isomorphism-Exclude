module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Cover
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Matches

@[expose] public section

/-!
# Reading anchors in position order

The anchor list contains their suffix ranks. A right action uses
the inverse permutation, including when a test has been restricted
to a subgroup or an intermediate branch of the computation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

open GI.RAM.First.Affine.Chart

section

variable {G S X P : Type} [Group G] [Group S] {w : S →* Wreath G X}
    (d : Tables.Subset.Domain X) (R : Domain w P) {b : ℕ} (v : P ≃ Fin b)

def ranks := d.points.map fun x => (v (R.anchor x)).val

variable [Fintype X] [DecidableEq X]

theorem rank_entry (i : Fin (Fintype.card X)) :
    field (Codec.nat.list.put (ranks d R v)) (i.val+1) = (mark d R v i).val := by
  let l := ranks d R v
  change field (Codec.nat.put l.length ++ fields l) (i.val+1) = _
  have h : i.val < l.length := by
    unfold l ranks
    rw [List.length_map,Ordered.length]
    exact i.isLt
  rw [field_succ,field_fields l _ h]
  unfold l ranks at h ⊢
  rw [List.getElem_map]
  rfl

end

variable {α : Type} {Γ : Formula.Context α} {G S X P : α → Type} {n : α → ℕ}
    [∀ i, Group (G i)] [∀ i, Group (S i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (S i)]
    {w : ∀ i, S i →* Wreath (G i) (X i)} (d : ∀ i, Tables.Subset.Domain (X i))
    (R : ∀ i, Domain (w i) (P i))
    {b : α → ℕ} (v : ∀ i, P i ≃ Fin (b i))
    (hq : Num Γ (fun i => Fintype.card (X i))) (hb : Num Γ b)
    (j : ∀ i, Fin (Fintype.card (X i)))
    (hj : Num Γ (fun i => (j i).val))
    (marks : Word Γ (fun i => Codec.nat.list.put (ranks (d i) (R i) (v i))))

omit [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (S i)] in
include marks hj in
theorem read :
    Num Γ (fun i => (mark (d i) (R i) (v i) (j i)).val) :=
  (marks.field (hj.add (Num.const Γ 1))).congr (fun _ => rank_entry _ _ _ _)

omit [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (S i)] in
include hq hb marks hj in
theorem at_anchor :
    Seed.Matches Γ (fun i => (R i).action)
      (fun i => (R i).anchor (Ordered.slot (d i) (j i))) (fun i => cover (d i) (R i) (v i)) := by
  intro β Δ e r he g h hg hh
  let k := fun a => Fintype.card (X (e a))
  let x := fun a => (R (e a)).anchor (Ordered.slot (d (e a)) (j (e a)))
  let t := fun a => Fin.natAdd (k a) (v (e a) (x a))
  have hd := (hq.add hb).pull (Δ := Δ) e r he
  have ht : Num Δ (fun a => (t a).val) :=
    (hq.add (read d R v j hj marks)).pull e r he
  apply (Anchor.equal ((hg.inv hd).apply (j := t) ht) ((hh.inv hd).apply (j := t) ht)).congr
  intro a
  dsimp only [t,k]
  rw [inverse,inverse,Fin.val_inj,(Fin.natAdd_injective _ _).eq_iff,(v _).injective.eq_iff]

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

