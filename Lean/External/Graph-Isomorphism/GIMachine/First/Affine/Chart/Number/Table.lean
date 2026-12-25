module

public import GIMachine.First.Affine.Chart.Number.Order
public import GIMachine.First.Image.Membership

@[expose] public section

/-!
# Computing conjugation on the numbered simple factor

Each row is found by comparing the conjugated source lift with the
target lifts modulo the lower subgroup. Exactly one index contributes
to the sum of matching indices. The machine uses only permutation
tables on the original degree and the ordered list of lifts.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Number

open Formula GI.Tables.Fixed

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (u : ∀ i, Joint.Section (d i) (s i) (G i)) (w : ∀ i, (u i).Seed)
    (l : ∀ i, List (w i).K) (hn : Num Γ s)
    (hb : Image.PermList Γ (fun i => (u i).factor.lower.map (u i).base.action))
    (hl : Image.PermList Γ (fun i => (l i).map ((u i).upperBase.action.comp (w i).K.subtype)))
    (he : ∀ i, ordered (w i) (l i))

include hn hl in
theorem row (j : ∀ i, Fin (w i).order) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (u i).base.action (entry (he i) (j i)).val.val) := by
  let k (i : α) : Fin ((l i).map ((u i).upperBase.action.comp (w i).K.subtype)).length :=
    ⟨(j i).val, by rw [List.length_map, size (he i)]; exact (j i).isLt⟩
  apply Word.congr (hl.get hn (i := k) hj)
  intro i
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

variable (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (u i).base.action (g i)))

include hn hb hg in
theorem test (a b : ∀ i, Fin (w i).order)
    (ha : Scan.Table Γ (fun i => (u i).base.action (entry (he i) (a i)).val.val))
    (hc : Scan.Table Γ (fun i => (u i).base.action (entry (he i) (b i)).val.val)) :
    Num Γ (fun i => Image.bit (hit (he i) (g i) (a i) (b i))) := by
  let t (i : α) := (g i)⁻¹ * (entry (he i) (a i)).val.val * g i / (entry (he i) (b i)).val.val
  have ht : Scan.Table Γ (fun i => (u i).base.action (t i)) := by
    apply Word.congr ((((hg.inv hn).mul ha hn).mul hg hn).mul (hc.inv hn) hn)
    intro i
    simp only [t, div_eq_mul_inv, map_mul, map_inv]
  apply (hb.member ht hn).congr
  intro i
  rw [listGroup_map, (u i).factor.low, Subgroup.mem_map_iff_mem (u i).base.injective]
  rfl

variable (δ : ∀ i, MulAut (w i).T) (hf : ∀ i t, (δ i t).val = (u i).shift (g i) t.val)

include hn hb hl he hg hf in
theorem locate (ho : Num Γ (fun i => (w i).order))
    (a : ∀ i, Fin (w i).order) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => ((w i).number.permCongr (δ i).toEquiv (a i)).val) := by
  let n := fun i => (w i).order
  have left := row u w l hn hl he a ha
  have right := row (Γ := Γ.bindFin n) (fun j => u j.1) (fun j => w j.1) (fun j => l j.1)
    (hn.liftFin n) (hl.liftFin n) (fun j => he j.1) Sigma.snd (Num.finIndex Γ n)
  have ok := test (Γ := Γ.bindFin n) (fun j => u j.1) (fun j => w j.1) (fun j => l j.1)
    (hn.liftFin n) (hb.liftFin n) (fun j => he j.1) (fun j => g j.1) (hg.liftFin n)
    (fun j => a j.1) Sigma.snd (left.liftFin n) right
  apply (ho.sumFin (f := fun i b => Image.bit (hit (he i) (g i) (a i) b) * b.val)
    (ok.mul (Num.finIndex Γ n))).congr
  intro i
  have eq := hit_iff (he i) (g i) (δ i) (hf i) (a i)
  rw [Finset.sum_eq_single_of_mem ((w i).number.permCongr (δ i).toEquiv (a i))
    (Finset.mem_univ _)]
  · rw [Image.bit_true ((eq _).mpr rfl), one_mul]
  · intro j _ ne
    rw [Image.bit_false (mt (eq j).mp (Ne.symm ne)), zero_mul]

include hn hb hl he hg hf in
theorem table : Scan.Table Γ (fun i => (w i).number.permCongr (δ i).toEquiv) := by
  have ho : Num Γ (fun i => (w i).order) :=
    hl.count.congr (fun i => (List.length_map _).trans (size (he i)))
  let n := fun i => (w i).order
  exact Scan.table ho (locate (Γ := Γ.bindFin n) (fun j => u j.1) (fun j => w j.1) (fun j => l j.1)
    (hn.liftFin n) (hb.liftFin n) (hl.liftFin n) (fun j => he j.1) (fun j => g j.1)
    (hg.liftFin n) (fun j => δ j.1) (fun j => hf j.1) (ho.liftFin n) Sigma.snd
    (Num.finIndex Γ n))

end GI.RAM.First.Affine.Chart.Number
