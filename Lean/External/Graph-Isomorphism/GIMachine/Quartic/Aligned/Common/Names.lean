module

public import GIMachine.Quartic.Aligned.Common.Stabilizers

@[expose] public section

/-!
# Computing canonical row labels and their action

Names are the first successful points in the given order. On a used
name the action reads the original point image and names it again.
Every unused name is fixed. The computation also handles empty rows.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First First.Image GI.Faithful GI.Faithful.Linked GI.Faithful.Linked.CommonData

noncomputable def labels (J : Job) : Names J.n :=
  letI := Job.groupEq J.C
  J.T.names

noncomputable def original (J : Job) : J.H →* Perm J.n :=
  letI := Job.groupEq J.C
  J.T.original

theorem original_apply (J : Job) (g : J.H) (p : Fin J.n) :
    original J g p = if (labels J).name p = p then (labels J).name (J.points g p) else p := rfl

theorem labels_iff (J : Job) (p q : Fin J.n) :
    (labels J).same p q = true ↔ J.owner q = J.owner p ∧
      Names.both (MonoidHom.id (Perm J.n)) (J.residual (J.owner p)) p q = true := by
  let := Job.groupEq J.C
  let i := J.owner p
  change (decide (J.owner q = J.owner p) &&
    Names.both (J.C.presented.P.cut i) (J.T.generators i) p q) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right' (same_image _ _ _ (listGroup_map _ _) p q).symm

theorem earlier {n : ℕ} (L : Names n) (i j : Fin n) (h : j.val < (L.name i).val) :
    ¬L.same i j = true := by
  intro e
  have h' : L.name i ≤ j :=
    Finset.min'_le (L.peers i) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,e⟩)
  exact (not_le.mpr h) h'

namespace Data

variable {α : Type} {Γ : Context α} {z : α → Job} (h : Data Γ z)

include h

theorem same (p q : ∀ a, Fin (z a).n)
    (hp : Num Γ (fun a => (p a).val)) (hq : Num Γ (fun a => (q a).val)) :
    Num Γ (fun a => Image.bit ((labels (z a)).same (p a) (q a) = true)) := by
  have ho := fin_bit (p := fun a => (z a).owner (q a)) (q := fun a => (z a).owner (p a))
    (h.owner q hq) (h.owner p hp)
  have hl := h.residual (fun a => (z a).owner (p a)) (h.owner p hp)
  exact (bit_and ho (both_word (p := p) (q := q) h.n hl hp hq)).congr
    fun a => congrArg Image.bit (propext (labels_iff (z a) (p a) (q a)).symm)

theorem name (p : ∀ a, Fin (z a).n) (hp : Num Γ (fun a => (p a).val)) :
    Num Γ (fun a => ((labels (z a)).name (p a)).val) := by
  let n := fun a => (z a).n
  have hs := (h.liftFin n).same (fun b => p b.1) Sigma.snd
    (hp.liftFin n) (Num.finIndex Γ n)
  exact firstFin h.n (p := fun a j => (labels (z a)).same (p a) j = true)
    hs (fun a => (labels (z a)).name (p a)) (fun _ => Names.related _ _)
    (fun _ _ => earlier _ _ _)

theorem active (p : ∀ a, Fin (z a).n) (hp : Num Γ (fun a => (p a).val)) :
    Num Γ (fun a => Image.bit ((labels (z a)).name (p a) = p a)) :=
  fin_bit (p := fun a => (labels (z a)).name (p a)) (q := p) (h.name p hp) hp

theorem action (g : ∀ a, (z a).H)
    (hg : Scan.Table Γ (fun a => (z a).points (g a))) :
    Scan.Table Γ (fun a => original (z a) (g a)) := by
  let n := fun a => (z a).n
  have hi := Num.finIndex Γ n
  have hname := (h.liftFin n).name Sigma.snd hi
  have hval := (h.liftFin n).name (fun b => (z b.1).points (g b.1) b.2)
    ((hg.liftFin n).apply (j := Sigma.snd) hi)
  apply Scan.table h.n
  apply (hname.iteEq hi hval hi).congr
  intro b
  rw [original_apply]
  simp only [Fin.val_inj]
  split <;> rfl

end Data
end GI.RAM.Quartic.Aligned.Common
