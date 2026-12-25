module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Search.Fix

@[expose] public section

/-!
# Selecting the first moved or nontrivial position

The branch test is a scan of the generator-position product in its
given order. Only the selected position rank is needed downstream.
The nontrivial generator itself witnesses the hypothesis of the
chosen image construction.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

open GI.RAM.QuarticProjection.Listed

namespace Pass

variable (x : Pass)

abbrev moves := Selection.moves x.a.w x.ι
abbrev active := Selection.nonzero x.a.w x.ι

theorem image (g : x.J) (y : x.a.X) :
    (x.motion g)⁻¹ (x.rank y) = x.rank (x.outerAct.act y g) := by
  rw [x.motion_eq,← map_inv]
  change x.rank (x.outerAct.toPerm g⁻¹ (x.rank.symm (x.rank y))) = _
  rw [x.rank.symm_apply_apply,map_inv,RightAction.inv_toPerm_apply]

end Pass

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}

namespace Known

variable (h : Known Γ x)
include h

theorem motion_bit (g : ∀ i, (x i).J) (y : ∀ i, (x i).a.X)
    (hg : Scan.Table Γ (fun i => (x i).jact (g i)))
    (hy : Num Γ (fun i => ((x i).rank (y i)).val)) :
    Num Γ (fun i => bit ((x i).moves (g i,y i))) := by
  have ht := h.motion.table g hg
  apply (bit_not (Anchor.equal ((ht.inv h.scene.count).apply
    (j := fun i => (x i).rank (y i)) hy) hy)).congr
  intro i
  simp only [Pass.image,Fin.val_inj,Equiv.apply_eq_iff_eq,Pass.moves,Selection.moves,
    decide_eq_true_eq]

theorem local_bit (st : ∀ i, (x i).move = none) (g : ∀ i, (x i).J)
    (y : ∀ i, (x i).a.X) (hg : Scan.Table Γ (fun i => (x i).jact (g i)))
    (hy : Num Γ (fun i => ((x i).rank (y i)).val)) :
    Num Γ (fun i => bit ((x i).active (g i,y i))) := by
  have h1 : Scan.Table Γ (fun i => (x i).jact 1) :=
    Word.congr (Scan.Table.identity h.scene.degree) (fun i => by simp)
  have ht := h.compares st y hy (Δ := Γ) id id (fun _ _ => rfl) g (fun _ => 1) hg h1
  apply (bit_not ht).congr
  intro i
  simp only [id_eq,map_one,Pass.active,Selection.nonzero,decide_eq_true_eq]
  rfl

theorem move_tests :
    Num (Γ.bindFin fun i => (x i).sites.length)
      (fun z => bit ((x z.1).moves ((x z.1).sites.get z.2))) := by
  let n := fun i => (x i).sites.length
  have H : Known (Γ.bindFin n) (fun z => x z.1) := h.pull Sigma.fst some (fun _ _ => rfl)
  exact H.motion_bit (fun z => ((x z.1).sites.get z.2).1) (fun z => ((x z.1).sites.get z.2).2)
    (H.source Sigma.snd (Num.finIndex Γ n)) (H.position Sigma.snd (Num.finIndex Γ n))

theorem local_tests (st : ∀ i, (x i).move = none) :
    Num (Γ.bindFin fun i => (x i).sites.length)
      (fun z => bit ((x z.1).active ((x z.1).sites.get z.2))) := by
  let n := fun i => (x i).sites.length
  have H : Known (Γ.bindFin n) (fun z => x z.1) := h.pull Sigma.fst some (fun _ _ => rfl)
  exact H.local_bit (fun z => st z.1) (fun z => ((x z.1).sites.get z.2).1)
    (fun z => ((x z.1).sites.get z.2).2) (H.source Sigma.snd (Num.finIndex Γ n))
    (H.position Sigma.snd (Num.finIndex Γ n))

theorem stationary : Num Γ (fun i => bit ((x i).move = none)) :=
  find_none (l := fun i => (x i).sites) (q := fun i => (x i).moves) h.site_count h.move_tests

variable (z : ∀ i, (x i).J × (x i).a.X)

theorem moved_rank (hz : ∀ i, (x i).move = some (z i)) :
    Num Γ (fun i => ((x i).rank (z i).2).val) := by
  obtain ⟨j,hj,he⟩ := find_some (l := fun i => (x i).sites)
    (q := fun i => (x i).moves) h.site_count h.move_tests (g := z) hz
  exact (h.position j hj).congr (fun i => by rw [he i])

theorem local_rank (st : ∀ i, (x i).move = none)
    (hz : ∀ i, (x i).atHome = some (z i)) :
    Num Γ (fun i => ((x i).rank (z i).2).val) := by
  obtain ⟨j,hj,he⟩ := find_some (l := fun i => (x i).sites)
    (q := fun i => (x i).active) h.site_count (h.local_tests st) (g := z) hz
  exact (h.position j hj).congr (fun i => by rw [he i])

end Known
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

