module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Alphabet

@[expose] public section

/-!
# Reading and writing board ranks

The scan of the factor alphabets has two address columns. The first
gives the factor index, and the second the index inside the alphabet.
No search through all words of a given length is performed.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Abelian.Heavy.Compute.Central GI.Faithful


open RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace Ready

section

variable {v : Atom.View} (F : BoardAt v)

theorem field_eq (f : F.Mark → ℕ) (k : Fin F.points.length) :
    field (RowMarks.column F.points f) k.val = f (F.rank.symm k) := by
  unfold RowMarks.column
  rw [field_fields _ _ (by rw [List.length_map]; exact k.isLt),List.getElem_map]
  rfl

theorem rank_iff (k : Fin F.points.length) (p : F.Mark) :
    ((F.rank.symm k).1.val = p.1.val ∧ (F.rank.symm k).2.val = p.2.val) ↔
      k = F.rank p := by
  obtain ⟨⟨a,t⟩,rfl⟩ := F.rank.surjective k
  obtain ⟨z,u⟩ := p
  rw [Equiv.symm_apply_apply,Fin.val_inj,F.rank.injective.eq_iff]
  constructor
  · rintro ⟨ha,he⟩
    change a = z at ha
    subst z
    exact congrArg (Sigma.mk a) (Fin.ext he)
  · rintro he
    exact ⟨congrArg Sigma.fst he,congrArg (fun v : F.Mark => v.2.val) he⟩

end

variable {α : Type} {Γ : Formula.Context α} {v : α → Atom.View}
    {F : ∀ i, BoardAt (v i)} {m : α → ℕ} (h : Ready Γ v F m)

include h

theorem read (k : ∀ i, Fin (F i).points.length) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((F i).rank.symm (k i)).1.val) ∧
    Num Γ (fun i => ((F i).rank.symm (k i)).2.val) := by
  let n := fun i => (F i).factors.maps.length
  let t := fun z : Σ i, Fin (n i) => ((F z.1).alphabet z.2).points.length
  have ht := ((h.liftFin n).data Sigma.snd (Num.finIndex Γ n)).size
  have emit : ∀ f : ∀ i, (F i).Mark → ℕ,
      Num ((Γ.bindFin n).bindFin t) (fun z => f z.1.1 ⟨z.1.2,z.2⟩) →
      Num Γ (fun i => f i ((F i).rank.symm (k i))) := by
    intro f hf
    have hw : Word Γ (fun i => RowMarks.column (F i).points (f i)) := by
      apply (tabulate h.projections.count (fun i a =>
        (List.finRange ((F i).alphabet a).points.length).flatMap (fun b =>
          Codec.nat.put (f i ⟨a,b⟩))) (tabulate ht (fun z b =>
          Codec.nat.put (f z.1 ⟨z.2,b⟩)) hf.put)).congr
      intro i
      exact (sigma_column (List.finRange (n i))
        (fun a => ((F i).alphabet a).points.length) (f i)).symm
    exact (hw.field hk).congr (fun i => field_eq (F i) (f i) (k i))
  exact ⟨emit (fun _ p => p.1.val) ((Num.finIndex Γ n).liftFin t),
    emit (fun _ p => p.2.val) (Num.finIndex (Γ.bindFin n) t)⟩

theorem rank (p : ∀ i, (F i).Mark)
    (ha : Num Γ (fun i => (p i).1.val)) (hb : Num Γ (fun i => (p i).2.val)) :
    Num Γ (fun i => ((F i).rank (p i)).val) := by
  let n := fun i => (F i).points.length
  obtain ⟨left,right⟩ := (h.liftFin n).read Sigma.snd (Num.finIndex Γ n)
  apply locate h.length (fun i => (F i).rank (p i))
  exact (bit_and (bit_eq_num left (ha.liftFin n)) (bit_eq_num right (hb.liftFin n))).congr
    (fun z => congrArg bit (propext (rank_iff (F z.1) z.2 (p z.1))))

end Ready
end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

