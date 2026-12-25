module

public import GIReduce.LogSquared.Coordinates.AtlasLift

@[expose] public section

/-!
# Faithful linear actions and the price of their listed domains
-/

namespace GI.LogSquared.Coordinates


noncomputable section
open GI.Position.Batches.Mixed GI.Vector.Coordinates Equiv
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    (A : Layout G X ι) (w : ι → ℕ) (u p : ℕ)

namespace Atlas
variable {A w u p} (D : Atlas A w u p)

open scoped MatrixGroups

def rep (i : ι) : D.lifted.locals i →* GL (D.chart i).I (D.chart i).F :=
  (D.chart i).matrix.comp (D.encode i).symm.toMonoidHom

theorem faithful (i : ι) : Function.Injective (D.rep i) :=
  (D.chart i).faithful.comp (D.encode i).symm.injective

theorem heavy_char (i : ι) (hi : Nat.clog 2 (u+2) ≤ w i) :
    CharP (D.chart i).F p := D.heavy i hi

theorem size (i : ι) :
    Nat.card (D.lifted.locals i) ≤ 2^(w i ^ 2) := by
  let _ := Fintype.ofList _ (D.chart i).elements.all
  rw [Nat.card_congr (D.encode i).symm.toEquiv]
  have h := (D.chart i).sizes.1
  rwa [(D.chart i).elements.length] at h

abbrev finite (i : ι) : Fintype (D.groups i) :=
  Fintype.ofList _ (D.chart i).elements.all

theorem domain [Finite ι] {r : ℕ} (h : LinearLayout A w u r p) :
    Nat.card D.lifted.Point ≤ u * 2^(r^2) := by
  let _ := D.finite
  apply (D.lifted.degree (t := r^2) _).trans (Nat.mul_le_mul_right _ h.slots)
  exact fun x => (D.size (A.color x)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (h.bounded x) _))

theorem heavy_weight (i : ι) :
    Nat.card (D.chart i).I * Nat.clog 2 (Nat.card (D.chart i).F) = w i :=
  (D.chart i).weight

end Atlas
end
end GI.LogSquared.Coordinates

