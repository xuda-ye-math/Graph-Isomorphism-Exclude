module

public import GITheory.LogSquared.Classical.CatalogCover
public import GITheory.Group.Height.Outer.PSU.Recognize.Stabilizer
public import GITheory.Group.Height.Outer.PSU.Matrix.Block
public import GITheory.Group.Height.Outer.PSU.Cover.Projective

@[expose] public section

/-!
# The trace-zero centre and its commutator pairing
-/

namespace GI.LogSquared.Classical.Twist.Data.Unitary
open CFSG.Open GI.Height.OuterBudget.Unitary Multiplicative
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] [StarRing F] {n q : ℕ}

abbrev Col (n : ℕ) (F : Type) := Fin n → F

def traceZero (F : Type) [Field F] [StarRing F] : AddSubgroup F where
  carrier := {z | z + star z = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x + star x = 0 at hx
    change y + star y = 0 at hy
    change x+y + star (x+y) = 0
    rw [star_add,add_add_add_comm,hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change -x + star (-x) = 0
    rw [star_neg,← neg_add,show x + star x = 0 from hx,neg_zero]

def test (z : F) : traceZero F :=
  ⟨z-star z,by change _ + star (z-star z) = 0; rw [star_sub,star_star]; ring⟩

def correction (k : F) (x y : Col n F) : traceZero F :=
  ⟨k * B y x - star k * B x y,by
    change _ + star (k * B y x - star k * B x y) = 0
    rw [star_sub,star_mul,star_mul,star_star,star_B,star_B]
    ring⟩

def pairing (n : ℕ) (k : F) : Col n F →+ Col n F →+ traceZero F where
  toFun x :=
    { toFun := correction k x
      map_zero' := by apply Subtype.ext; simp [correction]
      map_add' := fun y z => by
        apply Subtype.ext
        simp [correction,B_add,add_B]
        ring }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    apply Subtype.ext
    simp [correction]
  map_add' := fun x y => by
    apply AddMonoidHom.ext
    intro z
    apply Subtype.ext
    simp [correction,B_add,add_B]
    ring

theorem detect {k : F} (hk : k + star k = 1) (z : F) (x : Col n F) (hx : x ≠ 0) :
    ∃ y, ofAdd (pairing n k y x - pairing n k x y) = ofAdd (test z) := by
  obtain ⟨w,hw⟩ := not_forall.mp (mt Recognize.B_separates hx)
  have hn : B x w ≠ 0 := fun he => hw (by rw [← star_B x w,he,star_zero])
  let y := (z / B x w) • w
  have h : B x y = z := by unfold y; rw [B_smul,div_mul_cancel₀ _ hn]
  refine ⟨y,congrArg ofAdd (Subtype.ext ?_)⟩
  change (k*B x y - star k*B y x) - (k*B y x - star k*B x y) = z - star z
  rw [← star_B x y,h]
  linear_combination (z - star z)*hk

theorem trace_card {p r : ℕ} (hp : p.Prime) (h : Nat.card F = (p^r)^2) :
    ∃ i, Nat.card (traceZero F) = p^i := by
  have hd := (traceZero F).card_addSubgroup_dvd_card
  rw [h,← pow_mul] at hd
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨j,hj⟩

end
end GI.LogSquared.Classical.Twist.Data.Unitary
