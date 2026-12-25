module

public import GIReduce.Bound.LogSquared.Wide.Resume
public import GIReduce.Bound.Ordinary.Linear.Dialogue

@[expose] public section

/-!
# A partial kernel scan at the squared-logarithm scale

The cut only applies to a listed layer. A solvable conjugation
image still permits an affine return over a larger layer. The
remaining quotient is tested before any descent takes place.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Stair
open GI.Faithful GI.Bound GI.Faithful.Ordinary GI.Faithful.Layer
variable {d w p e : ℕ} {j : Internal d} {c : Rules} (F : Frame j) (hd : 5 ≤ d)

def cap (j : Internal d) (hd : 5 ≤ d) := scale d * (j.single hd).measure^26

def route (hd : 5 ≤ d) :
    Stairs (cap j hd) (F.goal hd) (Slice.start (j.single hd).J) :=
  Stairs.build _ _ _ F.full

abbrev question (hd : 5 ≤ d) := (j.single hd).before (route F hd)

def upper (hd : 5 ≤ d) := Nat.clog 2 (question F hd).pureTop.J.order

theorem upper_eq : upper F hd = (question F hd).pureTop.topLog := by
  rw [upper,TopBase.order_eq]
  rfl

theorem index_eq : (question F hd).pureTop.J.logIndex = upper F hd := by
  let J := (question F hd).pureTop.J
  have he : J.cyclicLifts = [] := rfl
  have h : J.subgroup = ⊥ := by
    rw [TopBase.subgroup,he,List.map_nil]
    simp [listGroup]
  rw [upper_eq]
  change Nat.clog 2 (Nat.card (J.cover.denote ⧸ J.subgroup)) = Nat.clog 2 (Nat.card J.cover.denote)
  rw [← Subgroup.index_eq_card,h,Subgroup.index_bot]

theorem upper_le : upper F hd ≤ j.logOrder := by
  rw [upper_eq]
  apply Nat.clog_mono_right
  change Nat.card ((j.single hd).J.cover.group ⧸ (route F hd).last.group) ≤
    Nat.card ((j.single hd).J.cover.group ⧸ (j.single hd).J.cover.denominator)
  rw [← Subgroup.index_eq_card,← Subgroup.index_eq_card]
  exact Nat.le_of_dvd (by rw [Subgroup.index_eq_card]; exact Nat.card_pos)
    (Subgroup.index_dvd_of_le (route F hd).ascending)

private theorem cascade {x y z a b : ℕ} (h : x ≤ y^a) (g : y ≤ z^b) :
    x ≤ z^(b*a) := by
  rw [pow_mul z]
  exact h.trans (Nat.pow_le_pow_left g _)

theorem length : (question F hd).pureTop.measure ≤ j.measure^packetExponent := by
  unfold packetExponent
  exact cascade ((j.single hd).before_length (route F hd)) (j.single_size hd)

def Fits (c : Rules) : Prop :=
  upper F hd ≤ (F.topCount hd + F.meanCount hd + 1) *
    c.ambient.eval (d+2) (Nat.clog 2 j.measure+1) ∧
  (F.topCount hd = 0 → upper F hd ≤ (d+2+Nat.clog 2 j.measure)^c.index)

instance (c : Rules) : Decidable (Fits F hd c) := by unfold Fits; infer_instance

private theorem order_eq {G : Type} [Group G] {U V : Subgroup G} (h : U = V) :
    Nat.card (G ⧸ U) = Nat.card (G ⧸ V) := by rw [h]

theorem fits_of_reached (h : (route F hd).last.group = F.kernel) : Fits F hd c := by
  have hu : (question F hd).pureTop.topLog = F.topLog :=
    congrArg (Nat.clog 2) (order_eq (G := j.cover.group) h)
  rw [Fits,upper_eq,hu,F.topCount_eq]
  constructor
  · exact ((Nat.le_add_right _ _).trans (Nat.le_succ _)).trans
      (Nat.le_mul_of_pos_right _ (c.ambient.pos (by omega) (Nat.succ_pos _)))
  intro ht
  rw [ht]
  exact Nat.zero_le _

end GI.LogSquared.Wide.Stair
