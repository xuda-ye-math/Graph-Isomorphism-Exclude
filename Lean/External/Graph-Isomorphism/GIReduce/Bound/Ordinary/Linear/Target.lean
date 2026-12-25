module

public import GIReduce.Bound.Ordinary.Linear.Packet

@[expose] public section

/-!
# The ordinary kernel as the stopping point

Use the specified kernel as the upper endpoint of the search.
When the chain reaches that subgroup, its remaining quotient is
exactly the original top and no auxiliary base is needed.
-/

namespace GI.Faithful.Ordinary

open GI.Bound GI.Faithful.Layer

def packetExponent := 13*(26*14)

def packetPrice : Monomial := ⟨0,packetExponent⟩

namespace Frame

variable {d : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d)

def goal (hd : 5 ≤ d) : Slice (j.single hd).J :=
  @Slice.ofList d j.base F.kernel F.normal F.generators F.generated

/-- Only the prescribed kernel pass uses the shorter list threshold.
The cost proof can still use the reserve for the full linear probe. -/
abbrev allowance (hd : 5 ≤ d) := (Scales.mk d).W * (j.single hd).measure ^ 26

theorem allowance_le (hd : 5 ≤ d) :
    allowance (j := j) hd ≤ Layer.allowance d (j.single hd).measure :=
  Nat.mul_le_mul_right _ (Scales.mk d).W_le_F

def route (hd : 5 ≤ d) :
    Stairs (allowance (j := j) hd) (F.goal hd) (Slice.start (j.single hd).J) :=
  Stairs.build _ _ _ F.full

abbrev question (hd : 5 ≤ d) := (j.single hd).before (F.route hd)

def Reached := (F.route hd).last.group = F.kernel

instance reaches : Decidable (F.Reached hd) :=
  letI := (F.goal hd).leTest (F.route hd).last
  decidable_of_iff ((F.goal hd).group ≤ (F.route hd).last.group)
    ⟨fun h => le_antisymm (F.route hd).contained h,fun h => h.ge⟩

private theorem quotient_order {G : Type} [Group G] {U V : Subgroup G}
    (h : U = V) : Nat.card (G ⧸ U) = Nat.card (G ⧸ V) := by rw [h]

theorem top_eq (h : F.Reached hd) : (F.question hd).pureTop.topLog = F.topLog := by
  exact congrArg (Nat.clog 2) (quotient_order (G := j.cover.group) h)

theorem index_eq :
    (F.question hd).pureTop.J.logIndex = (F.question hd).pureTop.topLog := by
  let J := (F.question hd).pureTop.J
  have he : J.cyclicLifts = [] := rfl
  have h : J.subgroup = ⊥ := by
    rw [TopBase.subgroup,he,List.map_nil]
    simp [listGroup]
  change Nat.clog 2 (Nat.card (J.cover.denote ⧸ J.subgroup)) = Nat.clog 2 (Nat.card J.cover.denote)
  rw [← Subgroup.index_eq_card,h,Subgroup.index_bot]

private theorem cascade {x y z a b : ℕ} (h : x ≤ y^a) (k : y ≤ z^b) :
    x ≤ z^(b*a) := by
  rw [pow_mul z]
  exact h.trans (Nat.pow_le_pow_left k _)

theorem question_length : (F.question hd).pureTop.measure ≤ j.measure^packetExponent := by
  unfold packetExponent
  exact cascade ((j.single hd).before_length (F.route hd)) (j.single_size hd)

theorem question_bits :
    (F.question hd).pureTop.measure ≤ packetPrice.eval (Scales.mk d).P j.measure := by
  rw [packetPrice,Monomial.eval,pow_zero,one_mul]
  exact F.question_length hd

theorem reached_allowed (c : Rules) (h : F.Reached hd)
    (hb : packetPrice.eval (Scales.mk d).P j.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure) :
    F.Allowed c (F.question hd).pureTop := by
  have hp := (Scales.mk d).P_pos
  have hx := Nat.succ_pos (Nat.clog 2 j.measure)
  refine ⟨(F.question_bits hd).trans hb, ?_,?_,?_⟩
  · rw [F.top_eq hd h]
    exact (show F.topLog ≤ F.scale by unfold scale; omega).trans
      (Nat.le_mul_of_pos_right _ (c.ambient.pos hp hx))
  · exact Nat.mul_pos (Nat.succ_pos _) (c.base.pos hp hx)
  · intro he
    rw [F.index_eq hd,F.top_eq hd h,he]
    exact Nat.zero_le _

end Frame
end GI.Faithful.Ordinary
