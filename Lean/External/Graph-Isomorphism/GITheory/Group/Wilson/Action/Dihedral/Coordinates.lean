module

public import GITheory.Group.Wilson.Action.Dihedral.Generators
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Reading the dihedral permutation on coordinate hyperplanes

Two orbits of eight coordinates realize the sixteen root indices.
A torus element preserves each coordinate hyperplane while the two
involutions permute them. Distinct hyperplanes give uniqueness of
the resulting permutation without a presentation of the group.
-/

namespace GI.Wilson

open Point

def rootPoint : Fin 16 → Point :=
  ![m2,am2,bm4,am4,m4,am3,bm3,am1,p2,ap2,bp4,ap4,p4,ap3,bp3,ap1]

theorem rootPoint_injective : Function.Injective rootPoint := by
  change ∀ ⦃i j : Fin 16⦄, rootPoint i = rootPoint j → i = j
  decide

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

def RootMove (n : N τ) (w : Equiv.Perm (Fin 16)) : Prop :=
  ∀ (i : Fin 16) (x : Space F), n.val.val x (rootPoint (w i)) = 0 ↔ x (rootPoint i) = 0

theorem RootMove.unique {n : N τ} {w v : Equiv.Perm (Fin 16)}
    (hw : RootMove n w) (hv : RootMove n v) : w = v := by
  apply Equiv.ext
  intro i
  apply rootPoint_injective
  by_contra h
  let y : Space F := fun j => if j = rootPoint (w i) then 1 else 0
  obtain ⟨x,hx⟩ := n.val.val.surjective y
  have he := (hw i x).trans (hv i x).symm
  rw [hx] at he
  simp [y,Ne.symm h] at he

theorem RootMove.mul {n m : N τ} {w v : Equiv.Perm (Fin 16)}
    (hw : RootMove n w) (hv : RootMove m v) : RootMove (n*m) (w*v) :=
  fun i x => (hw (v i) (m.val.val x)).trans (hv i x)

theorem RootMove.torus_step (n : N τ) (hn : n.val ∈ H τ) : RootMove n 1 := by
  obtain ⟨a,b,he⟩ := (mem_H τ _).mp hn
  intro i x
  rw [← he,torus_apply,Equiv.Perm.one_apply]
  exact mul_eq_zero.trans (or_iff_right (Units.ne_zero _))

variable (τ)

theorem rootMove_rhoN : RootMove (rhoN τ) rhoPerm := by
  intro i x
  fin_cases i <;> rfl

theorem rootMove_sigmaN : RootMove (sigmaN τ) sigmaPerm := by
  intro i x
  fin_cases i <;> rfl

theorem exists_rootMove (g : N τ) : ∃ w, RootMove g w := by
  refine N_induction τ (fun n => ∃ w, RootMove n w) ⟨1,fun _ _ => Iff.rfl⟩
    (fun n hn => ⟨1,RootMove.torus_step n hn⟩) ⟨_,rootMove_rhoN τ⟩
    ⟨_,rootMove_sigmaN τ⟩ ?_ g
  rintro n m ⟨w,hw⟩ ⟨v,hv⟩
  exact ⟨_,hw.mul hv⟩

noncomputable def rootPerm : N τ →* Equiv.Perm (Fin 16) where
  toFun n := (exists_rootMove τ n).choose
  map_one' := (exists_rootMove τ 1).choose_spec.unique (fun _ _ => Iff.rfl)
  map_mul' n m := (exists_rootMove τ (n*m)).choose_spec.unique
    ((exists_rootMove τ n).choose_spec.mul (exists_rootMove τ m).choose_spec)

theorem rootPerm_spec (n : N τ) : RootMove n (rootPerm τ n) :=
  (exists_rootMove τ n).choose_spec

theorem rootPerm_H (n : N τ) (hn : n.val ∈ H τ) : rootPerm τ n = 1 :=
  (rootPerm_spec τ n).unique (.torus_step n hn)

theorem rootPerm_rhoN : rootPerm τ (rhoN τ) = rhoPerm :=
  (rootPerm_spec τ _).unique (rootMove_rhoN τ)

theorem rootPerm_sigmaN : rootPerm τ (sigmaN τ) = sigmaPerm :=
  (rootPerm_spec τ _).unique (rootMove_sigmaN τ)

theorem rootPerm_turnN : rootPerm τ (turnN τ) = turnPerm := by
  rw [turnN,map_mul,rootPerm_rhoN,rootPerm_sigmaN,turnPerm]

theorem rootPerm_neg (n : N τ) : ∀ i, rootPerm τ n (i + 8) = rootPerm τ n i + 8 := by
  refine N_induction τ (fun g => ∀ i, rootPerm τ g (i + 8) = rootPerm τ g i + 8)
    ?_ ?_ ?_ ?_ ?_ n
  · simp
  · intro h hh
    rw [rootPerm_H τ h hh]
    exact fun _ => rfl
  · rw [rootPerm_rhoN]
    exact rhoPerm_neg
  · rw [rootPerm_sigmaN]
    exact sigmaPerm_neg
  intro g h hg hh i
  rw [map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hh,hg]

end GI.Wilson
