module

public import GIE.Actions.Action
public import GIE.Arrays.Packing

@[expose] public section

/-! # Matching two boundary frames and a distinguished index -/

noncomputable section
namespace GIE.Pasting

open GI Equiv GIE.Records GI.FiniteAlgebra.Transport

variable {G H : Type} [Group G] [Group H] {n m b t : ℕ}
open GIE.Actions GIE.Arrays

abbrev Frame (n b : ℕ) := Fin n → Fin b → Prop

def Align (P Q : Frame n b) (g : Maps n) (r : Maps b) : Prop :=
  ∀ x l, P (g x) (r l) ↔ Q x l

theorem Align.ternary {P P' Q Q' : Frame n b} {g h k : Maps n} {r s w : Maps b}
    (a : Align P Q g r) (d : Align P' Q h s) (e : Align P' Q' k w) :
    Align P Q' (g*h⁻¹*k) (r*s⁻¹*w) := by
  intro x l
  have f := (a (h⁻¹ (k x)) (s⁻¹ (w l))).trans (d (h⁻¹ (k x)) (s⁻¹ (w l))).symm
  simp only [Perm.inv_def,Equiv.apply_symm_apply] at f
  exact f.trans (e x l)

def paint (i : Fin m) (P : Frame n b) : Fin (m+n*b) → Prop :=
  Fin.addCases (fun j => i = j) (fun z => P z.divNat z.modNat)

theorem first (i j : Fin m) (P : Frame n b) : paint i P (j.castAdd _) ↔ i = j := by
  simp [paint]

theorem rest (i : Fin m) (P : Frame n b) (x : Fin n) (a : Fin b) :
    paint i P (Fin.natAdd m (finProdFinEquiv (x,a))) ↔ P x a := by
  rw [paint,Fin.addCases_right]
  exact iff_of_eq (congrArg (fun z : Fin n × Fin b => P z.1 z.2)
    (finProdFinEquiv.symm_apply_apply (x,a)))

def color (i : Fin m) (P : Frame n b) (z : Fin (m+n*b)) := binary (paint i P z)

theorem match_colors (i j : Fin m) (P Q : Frame n b) (a : Maps m) (g : Maps n) (r : Maps b) :
    (∀ y, color i P y = color j Q ((combine a (gridPerm g r))⁻¹ y)) ↔
      a j = i ∧ Align P Q g r := by
  let e := combine a (gridPerm g r)
  have v : (∀ y, color i P y = color j Q (e⁻¹ y)) ↔
      ∀ x, paint i P (e x) ↔ paint j Q x := by
    rw [← e.forall_congr_right]
    simp only [Perm.inv_def,Equiv.symm_apply_apply,color,binary_injective.eq_iff,eq_iff_iff]
  apply v.trans
  constructor
  · intro h
    constructor
    · have u := h (j.castAdd (n*b))
      rw [show e = _ from rfl,left_apply,first,first] at u
      exact (u.mpr rfl).symm
    · intro x l
      have u := h (Fin.natAdd m (finProdFinEquiv (x,l)))
      simpa only [e,right_apply,grid_apply,rest] using u
  · rintro ⟨rfl,c⟩ x
    induction x using Fin.addCases with
    | left j => simp [e,left_apply,first]
    | right z =>
      obtain ⟨⟨x,l⟩,rfl⟩ := finProdFinEquiv.surjective z
      simp only [e,right_apply,grid_apply,rest,c x l]

end GIE.Pasting
