module

public import Isomorphism.First.Quartic.Ordinary.RowBall.Balls

@[expose] public section

/-!
# Choosing the control row of a part

The least owned row is selected by testing every candidate for
membership and for absence of a smaller member. When the set is
empty the root supplies the specified default.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked
open First.Quartic.LabelScheme (bit_exists bit_eq_num bit_forall)
open GI.Quartic.OrdinaryRAM.Regular.Rows

variable {α : Type} {Γ : Context α} {k l : α → ℕ}
    {Q : α → Type} [∀ b, Group (Q b)]
    {ρ : ∀ b, RightAction (Q b) (Fin (k b))}
    {A : ∀ b, Parts (ρ b) (Fin (l b))}

namespace Flags

def least {k : ℕ} (s : Finset (Fin k)) (i : Fin k) :=
  if h : s.Nonempty then s.min' h else i

theorem least_iff {k : ℕ} (s : Finset (Fin k)) (i j : Fin k) :
    (j ∈ s ∧ ¬∃ u ∈ s, u.val < j.val) ∨ (¬s.Nonempty ∧ j = i) ↔ j = least s i := by
  by_cases h : s.Nonempty
  · rw [least,dite_eq_left h]
    simp only [h,not_true_eq_false,false_and,or_false]
    constructor
    · rintro ⟨hj,hm⟩
      apply le_antisymm _ (s.min'_le j hj)
      exact not_lt.mp fun lt => hm ⟨_,s.min'_mem h,lt⟩
    rintro rfl
    exact ⟨s.min'_mem h,fun ⟨u,hu,lt⟩ => (not_lt.mpr (s.min'_le u hu)) lt⟩
  have hj : j ∉ s := fun hj => h ⟨j,hj⟩
  rw [least,dite_eq_right h]
  simp only [h,hj,not_false_eq_true,true_and,false_and,false_or]

variable {s : ∀ b, Finset (Fin (k b))}

theorem earlier (hk : Num Γ k) (hs : Flags Γ s) (j : ∀ b, Fin (k b))
    (hj : Num Γ (fun b => (j b).val)) :
    Num Γ (fun b => bit (∃ u ∈ s b, u.val < (j b).val)) := by
  have ht := Num.finIndex Γ k
  refine bit_exists (q := fun b u => u ∈ s b ∧ u.val < (j b).val) hk
    (bit_and ((Flags.liftFin hs k).item Sigma.snd ht) ?_)
  apply (ht.iteLt (hj.liftFin k) (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  split
  · exact (bit_true ‹_›).symm
  exact (bit_false ‹_›).symm

theorem select (hk : Num Γ k) (hs : Flags Γ s) (i : ∀ b, Fin (k b))
    (hi : Num Γ (fun b => (i b).val)) :
    Num Γ (fun b => (least (s b) (i b)).val) := by
  have ht := Num.finIndex Γ k
  have hv := (Flags.liftFin hs k).item Sigma.snd ht
  have he : Num Γ (fun b => bit (s b).Nonempty) :=
    bit_exists (q := fun b u => u ∈ s b) hk hv
  have hmin := earlier (hk.liftFin k) (Flags.liftFin hs k) Sigma.snd ht
  apply RowMarks.locate hk _
  apply (anyBit (bit_and hv (bit_not hmin))
    (bit_and ((bit_not he).liftFin k) (sameIndex ht (hi.liftFin k)))).congr
  exact fun _ => congrArg bit (propext (least_iff _ _ _))

end Flags

namespace Regions

variable {d m s n : α → ℕ} {G : α → Type} [∀ b, Group (G b)]
    {t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b)}
    {P : ∀ b, Parts (t b).S.rows (Fin (l b))}

theorem owned (h : Regions Γ P)
    (i : ∀ b, Fin (k b)) (hi : Num Γ (fun b => (i b).val))
    {u : α → ℕ} (hu : Num Γ u) (p : ∀ b, Fin (l b)) (hp : Num Γ (fun b => (p b).val)) :
    Flags Γ (fun b => Linked.Input.CompactRows.owned (P b) (i b) (u b) (p b)) := by
  have old := h.ball i hi hu
  have next := h.expand _ old
  have hj := Num.finIndex Γ k
  have hin := (Flags.liftFin next k).item Sigma.snd hj
  have ho := (h.liftFin k).owner _ (Flags.liftFin old k) Sigma.snd hj
  apply Flags.make h.rows
  apply (bit_and hin (sameIndex ho (hp.liftFin k))).congr
  intro z
  simp only [Linked.Input.CompactRows.owned,Finset.mem_filter,Parts.ball]

theorem sample (h : Regions Γ P)
    (i : ∀ b, Fin (k b)) (hi : Num Γ (fun b => (i b).val))
    {u : α → ℕ} (hu : Num Γ u) (p : ∀ b, Fin (l b)) (hp : Num Γ (fun b => (p b).val)) :
    Num Γ (fun b => (Linked.Input.CompactRows.sample (P b) (i b) (u b) (p b)).val) :=
  Flags.select h.rows (h.owned i hi hu p hp) i hi

end Regions
end GI.RAM.Quartic.Focus

