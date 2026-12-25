module

public import GITheory.Position.Batches.Selection.Correction
public import GIReduce.Position.Batches.Transversal

@[expose] public section

/-!
# Short orbits of kernels and of their labels

A normalizer test compares conjugates using generator membership. Each
kernel has a unique representative. A complete list of labels is the
product of this roster with coset representatives of the subgroup in J.
-/

namespace GI.Position.Batches.Selection.Flag

variable {H P : Type*} [Group H] {J : Subgroup H} [J.Normal]

abbrev Orbit (A : Subgroup J) := H ⧸ (action J).stabilizer A

def move (A : Subgroup J) : RightAction H (Orbit A) :=
  cosets ((action J).stabilizer A)

def atConjugate (A : Subgroup J) (h : H) : Orbit A :=
  (move A).act (QuotientGroup.mk 1) h

theorem at_eq (A : Subgroup J) (a b : H) :
    atConjugate A a = atConjugate A b ↔ (action J).act A a = (action J).act A b :=
  (cosets_iff ((action J).stabilizer A) a b).trans (equivalent A a b)

theorem at_onto (A : Subgroup J) : Function.Surjective (atConjugate A) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨x⁻¹,by rw [atConjugate,move,cosets_apply,inv_inv]⟩

theorem at_mul (A : Subgroup J) (a b : H) :
    (move A).act (atConjugate A a) b = atConjugate A (a*b) :=
  ((move A).act_mul _ a b).symm

section
variable [Fintype P] [DecidableEq P] [DecidableEq H]
  (ρ : RightAction H P) (ps : List P) (hρ : Function.Injective ρ.toPerm)
  (hp : ∀ p, p ∈ ps)

def normalizes (xs : List J) (h : H) : Bool :=
  xs.all fun x => Sift.fastMember (ρ.comap J.subtype) ps xs (MulAut.conjNormal h⁻¹ x)

include hρ hp in
theorem normalizes_iff (A : Subgroup J) (xs : List J) (ha : listGroup xs = A) (h : H) :
    normalizes ρ ps xs h ↔ h ∈ (action J).stabilizer A := by
  have : Finite H := Finite.of_injective _ hρ
  let e := (MulAut.conjNormal (H := J) h⁻¹).toMonoidHom
  have hb : normalizes ρ ps xs h ↔ A.map e ≤ A := by
    rw [normalizes,List.all_eq_true,← ha,Subgroup.map_le_iff_le_comap]
    simp only [Sift.fastMember_correct _ (restricted_faithful ρ J hρ) _ hp xs _]
    rw [listGroup, Subgroup.closure_le]
    rfl
  rw [hb]
  exact ⟨fun hl => Subgroup.eq_of_le_of_card_ge hl
    (Subgroup.card_map_of_injective (MulAut.conjNormal (H := J) h⁻¹).injective).ge,
    fun he => ((action J).mem_stabilizer _ _ |>.mp he).le⟩

def decOrbit (A : Subgroup J) (xs : List J) (ha : listGroup xs = A) : DecidableEq (Orbit A) :=
  cosetEq _ _ (normalizes_iff ρ ps hρ hp A xs ha)

end

variable (D : Flag J)
section
variable (s : List H) (hs : listGroup s = ⊤)
  [DecidableEq (Orbit D.K)]

def roster (n : ℕ) := Sift.stages (move D.K) (QuotientGroup.mk 1) s n

theorem unique (n : ℕ) : ((D.roster s n).map D.kernel).Nodup := by
  have h : ((D.roster s n).map (atConjugate D.K)).Nodup := Sift.stages_nodup _ _ _ _
  exact (List.Nodup.of_map _ h).map_on (fun a ha b hb he =>
    List.inj_on_of_nodup_map h ha hb ((at_eq D.K a b).mpr he))

variable [Finite H]

theorem length (n : ℕ) (hc : Nat.card H ≤ 2^n) : (D.roster s n).length ≤ n := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans
    ((D.number _ (D.unique s n)).trans (J.card_le_card_group.trans hc))

include hs in
theorem ready (n : ℕ) (hc : Nat.card H ≤ 2^n) : D.Roster (D.roster s n) := by
  refine ⟨fun x => ?_,D.unique s n⟩
  have h : atConjugate D.K x ∈ Sift.reached (move D.K) (QuotientGroup.mk 1) s n := by
    by_contra hn
    have ht := Sift.strict_growth (move D.K) (QuotientGroup.mk 1) s
      (show x ∈ listGroup s from hs.symm ▸ Subgroup.mem_top x) n hn
    rw [Sift.reached_card] at ht
    exact ht.not_ge (D.length s n hc)
  obtain ⟨a,ha,he⟩ := (Sift.mem_reached _ _ _).mp h
  exact ⟨a,ha,(at_eq D.K x a).mp he.symm⟩

end

variable (as : List H) (ts : List J)

def points : List (Orbit D.V) :=
  as.flatMap fun a => ts.map fun t => atConjugate D.V (t.val*a)

theorem points_length : (D.points as ts).length = as.length * ts.length := by
  simp [points,List.length_flatMap]

theorem points_full (r : D.Roster as) (ht : Covers D.V ts) : ∀ p, p ∈ D.points as ts := by
  intro p
  obtain ⟨x,rfl⟩ := at_onto D.V p
  obtain ⟨a,ha,he⟩ := r.cover x
  obtain ⟨j,hj⟩ := D.relabel _ ((equivalent _ _ _).mpr he)
  obtain ⟨t,ht,ht'⟩ := ht j
  have h : D.label j.val = D.label t.val := (equivalent D.V _ _).mp (by
    rw [RightAction.mem_stabilizer]
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv] using fixed D.V _ ht')
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨t,ht,(at_eq _ _ _).mpr ?_⟩⟩
  change D.label (t.val*a) = D.label x
  rw [D.label_mul,← h,← hj,← D.label_mul,inv_mul_cancel_right]

end GI.Position.Batches.Selection.Flag
