module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Grid
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Address
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Rows

@[expose] public section

/-!
# Compact alphabets for a moving row

The index of a letter is its rank in the ambient order, counting only
the letters of the row. Testing membership together with the rank
identifies the original letter uniquely, also for a singleton row.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

variable {α β : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {x : ∀ i, Linked.Paired (d i) (m i) (s i) (k i) (n i) (G i) (Q i)}

namespace LetterRank

variable {u : ℕ}

def rank (S : Finset (Fin u)) (t : ℕ) :=
  ∑ a : Fin u, if a.val < t then bit (a ∈ S) else 0

theorem count (S : Finset (Fin u)) (t : ℕ) :
    rank S t = (S.filter fun a => a.val < t).card := by
  have eq (a : Fin u) : bit (a ∈ S) = if a ∈ S then 1 else 0 := by
    split
    · exact bit_true ‹_›
    · exact bit_false ‹_›
  simp only [rank,eq,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_comm]

theorem position (S : Finset (Fin u)) (a : S) :
    rank S a.val.val = ((S.orderIsoOfFin rfl).symm a).val := by
  let e := S.orderIsoOfFin rfl
  rw [count]
  change _ = (e.symm a).val
  rw [← Fin.card_Iio (e.symm a)]
  symm
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi
    have h := e.strictMono (Finset.mem_Iio.mp hi)
    rw [e.apply_symm_apply] at h
    exact Finset.mem_filter.mpr ⟨(e i).property,h⟩
  · intro i _ j _ he
    exact e.injective (Subtype.ext he)
  · intro z hz
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hz
    let v : S := ⟨z,hm⟩
    have hv : v < a := hl
    exact ⟨e.symm v,Finset.mem_Iio.mpr (e.symm.strictMono hv),
      congrArg Subtype.val (e.apply_symm_apply v)⟩

theorem unique (S : Finset (Fin u)) (a : Fin u) (z : Fin S.card) :
    (a ∈ S ∧ rank S a.val = z.val) ↔ a = (S.orderIsoOfFin rfl z).val := by
  constructor
  · rintro ⟨ha,hr⟩
    let b : S := ⟨a,ha⟩
    have hb := Fin.ext ((position S b).symm.trans hr)
    simpa only [OrderIso.apply_symm_apply] using
      congrArg Subtype.val (congrArg (S.orderIsoOfFin rfl) hb)
  rintro rfl
  exact ⟨(S.orderIsoOfFin rfl z).property,
    (position S _).trans (congrArg Fin.val ((S.orderIsoOfFin rfl).symm_apply_apply z))⟩

end LetterRank

namespace PairData

variable (h : PairData Γ x)
include h

variable (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val))
include hj

theorem letterMember (z : ∀ i, Fin (n i)) (hz : Num Γ (fun i => (z i).val)) :
    Num Γ (fun i => bit (z i ∈ (x i).letters (j i))) := by
  apply (h.incidenceAt j z hj hz).congr
  intro i
  simp only [Paired.letters,Finset.mem_filter,Finset.mem_univ,true_and]

theorem letterRank {t : α → ℕ} (ht : Num Γ t) :
    Num Γ (fun i => LetterRank.rank ((x i).letters (j i)) (t i)) := by
  have hz := Num.finIndex Γ n
  have hm := (h.liftFin n).letterMember (fun z => j z.1) (hj.liftFin n) Sigma.snd hz
  exact Num.sumFin h.pointCount
    (f := fun i a => if a.val < t i then bit (a ∈ (x i).letters (j i)) else 0)
    (hz.iteLt (ht.liftFin n) hm (Num.const _ 0))

theorem letterCount : Num Γ (fun i => ((x i).letters (j i)).card) := by
  apply (h.letterRank j hj h.pointCount).congr
  intro i
  rw [LetterRank.count,Finset.filter_true_of_mem (fun a _ => a.isLt)]

theorem decodeLetter (z : ∀ i, Fin ((x i).letters (j i)).card)
    (hz : Num Γ (fun i => (z i).val)) :
    Num Γ (fun i => (((x i).alphabet (j i)).symm (z i)).val.val) := by
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.locate h.pointCount
    (fun i => (((x i).alphabet (j i)).symm (z i)).val)
  have hw := Num.finIndex Γ n
  have ha := (h.liftFin n).letterMember (fun y => j y.1) (hj.liftFin n) Sigma.snd hw
  have hb := (h.liftFin n).letterRank (fun y => j y.1) (hj.liftFin n) hw
  apply (bit_and ha (First.Quartic.LabelScheme.bit_eq_num hb (hz.liftFin n))).congr
  intro y
  exact congrArg bit (propext (LetterRank.unique _ y.2 (z y.1)))

end PairData
end GI.RAM.Quartic.Focus

