module

public import GIMachine.Quartic.Affine.Nonprincipal.Order

@[expose] public section

/-!
# The regular chart of an affine factor on the RAM

A row is represented by a lift in the original ambient group. Its
image under conjugation is the unique row differing from the
conjugated lift by an element of the silent denominator.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed.Input

open Formula Image GI.Faithful GI.Vector.Affine

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (i : ∀ a, (w a).Index)
    (hl : PermList Γ (fun a => ((w a).factorGens (i a)).map (u a)))
    (ho : Num Γ (fun a => (w a).order (i a)))
    (g : ∀ a, (w a).labels.stabilizer (i a))
    (hg : Scan.Table Γ (fun a => u a (g a).val))

include h hl ho in
theorem representative (j : ∀ a, Fin ((w a).order (i a))) (hj : Num Γ (fun a => (j a).val)) :
    Scan.Table Γ (fun a => u a (Regular.entry (w a) (i a) (j a)).val) := by
  have hr := h.representatives i hl ho
  let k (a : α) : Fin ((Regular.roots (w a) (i a)).map
      ((u a).comp ((w a).lift (i a)).subtype)).length :=
    ⟨(j a).val,by rw [List.length_map,Regular.size]; exact (j a).isLt⟩
  apply Word.congr (hr.get h.degree (i := k) hj)
  intro a
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

include h hg in
theorem hit_test (j k : ∀ a, Fin ((w a).order (i a)))
    (hj : Scan.Table Γ (fun a => u a (Regular.entry (w a) (i a) (j a)).val))
    (hk : Scan.Table Γ (fun a => u a (Regular.entry (w a) (i a) (k a)).val)) :
    Num Γ (fun a => bit (Regular.hit (w a) (i a) (g a) (j a) (k a))) := by
  let t := fun a => (g a).val * (Regular.entry (w a) (i a) (j a)).val * (g a).val⁻¹ /
    (Regular.entry (w a) (i a) (k a)).val
  have ht : Scan.Table Γ (fun a => u a (t a)) := by
    have hn := h.degree
    apply Word.congr ((((hg.mul hj hn).mul (hg.inv hn) hn).mul (hk.inv hn) hn))
    intro a
    simp only [t,div_eq_mul_inv,map_mul,map_inv]
  apply (h.lo.member ht h.degree).congr
  intro a
  rw [listGroup_map,(w a).lower.generated,Subgroup.mem_map_iff_mem (h.view a).some.faithful]
  rfl

include h hl ho hg

theorem image_index (j : ∀ a, Fin ((w a).order (i a))) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => ((w a).smallEmbedding (i a) ((w a).conjugation (i a) (g a)) (j a)).val) := by
  let n := fun a => (w a).order (i a)
  have left := h.representative i hl ho j hj
  have right := (h.liftFin n).representative (fun z => i z.1) (hl.liftFin n) (ho.liftFin n)
    Sigma.snd (Num.finIndex Γ n)
  have hit := (h.liftFin n).hit_test (fun z => i z.1) (fun z => g z.1) (hg.liftFin n)
    (fun z => j z.1) Sigma.snd (left.liftFin n) right
  apply (ho.sumFin (f := fun a k => bit (Regular.hit (w a) (i a) (g a) (j a) k) * k.val)
    (hit.mul (Num.finIndex Γ n))).congr
  intro a
  have eq := Regular.hit_iff (w a) (i a) (g a) (j a)
  rw [Finset.sum_eq_single_of_mem ((w a).smallEmbedding (i a) ((w a).conjugation (i a) (g a))
    (j a)) (Finset.mem_univ _)]
  · rw [bit_true ((eq _).mpr rfl),one_mul]
  · intro k _ ne
    rw [bit_false (mt (eq k).mp (Ne.symm ne)),zero_mul]

theorem smallEmbedding :
    Scan.Table Γ (fun a => (w a).smallEmbedding (i a) ((w a).conjugation (i a) (g a))) := by
  let n := fun a => (w a).order (i a)
  exact Scan.table ho ((h.liftFin n).image_index (fun z => i z.1) (hl.liftFin n)
    (ho.liftFin n) (fun z => g z.1) (hg.liftFin n) Sigma.snd (Num.finIndex Γ n))

end GI.RAM.First.Quartic.Inflation.Affine.Seed.Input
