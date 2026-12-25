module

public import GITheory.LogSquared.Classical.SpStabilizer
public import GITheory.LogSquared.Classical.Ladder

@[expose] public section

/-!
# Reading stabilizers in the original space at every rank
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

variable {m : ℕ} {ι : StatedSp n F →* StatedSp m F} {i : Col n F →+ Col m F}

abbrev Slice (ι : StatedSp n F →* StatedSp m F) (i : Col n F →+ Col m F) :=
  Inclusion (form n F).value (form m F).value shift shift ι i

theorem pull (e : Slice ι i) (g : StatedSp n F) (v : Col n F) (h : ι g • i v = i v) :
    act g v = v := by
  have he : i (act g v) = i v := (e.action g v).symm.trans h
  by_contra hne
  obtain ⟨w,hw⟩ := (form n F).unit _ (sub_ne_zero.mpr hne)
  rw [← e.pair,map_sub,he,sub_self,map_zero] at hw
  exact zero_ne_one hw

theorem small_flag {p q a : ℕ} (e : Slice ι i) (h : 16 ≤ 2*n) (k : 2*n ≤ 19) :
    Ladder.{0} (Col m F) p q a ι (2*n) := by
  let u : (Fin n ⊕ Fin n) ≃ Fin (2*n) :=
    Fintype.equivFinOfCardEq (by simp [two_mul])
  refine .small h k (fun j => i (Pi.single (u.symm j) 1)) ?_
  intro g hg
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  have he := pull e g _ (hg (u j))
  rw [Equiv.symm_apply_apply] at he
  change act g _ = act 1 _
  rw [act_one]
  exact he

variable {φ : StatedSp (n+1) F →* StatedSp m F} {k : Col (n+1) F →+ Col m F}

theorem marks [Finite F] (e : Slice φ k) :
    ∃ v : Fin 2 → Col m F, ∀ g, (∀ j, φ g • v j = v j) → ∃ l, embed l = g := by
  let v : Fin 2 → Plane n F := ![start n F,finish n F]
  refine ⟨fun j => k (coords.symm (v j)),fun g hg => ?_⟩
  have he (j : Fin 2) : planeAct g (v j) = v j := by
    rw [planeAct_apply,pull e g _ (hg j),LinearEquiv.apply_symm_apply]
  exact stabilizer (he 0) (he 1)

omit [Field F] in
theorem col_size [Fintype F] (n : ℕ) : Fintype.card (Col n F) = (Nat.card F)^(2*n) := by
  simp [Col,two_mul,Nat.card_eq_fintype_card]

theorem prime_exponent (p : ℕ) [CharP F p] (x : Col n F) : p • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F p,zero_smul]

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
