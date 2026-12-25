module

public import GITheory.Position.Five

@[expose] public section

/-!
# Eliminate every fixed child at a special node

The alternating point stabilizer has degree one less than the node.
The least normal lift of a subgroup fixing a child lies in the lift
of its stabilizer. This suppresses the entire local action on that
child, simultaneously for every such child.
-/

noncomputable section
namespace GI.Position

variable {S X G T : Type*} [Group S] [Group G] [Group T] {D : Slots S X}

theorem LocalAction.over_inactive (R : LocalAction D) [Finite G] {p : G →* T}
    (hp : Function.Surjective p) (i : G →* S) {V W : Subgroup T}
    [Group.IsPerfect V] [IsSimpleGroup W] [Group.IsPerfect W] (hvw : V ≤ W)
    (U : Finset X) (h : ∀ g, p g ∈ W → ∀ x, R.move (i g) x ∈ U ↔ x ∈ U)
    (hperm : U.card.factorial < Nat.card W)
    (hlocal : ∀ x ∈ U, Nat.card (R.atSlot x).Q < Nat.card W) :
    ∀ x ∈ U, (over hp V).map i ≤ D.idle x := by
  let L := liftAt hp W
  let j := (i.comp (W.comap p).subtype).comp L.J.subtype
  have he : j.range = (over hp W).map i := by
    rw [MonoidHom.range_comp, L.J.subtype_range, over, Subgroup.map_map]
  have hfix := R.inactive L j U (fun g => h g.val.val g.val.property) hperm hlocal
  rw [he] at hfix
  exact fun x hx => (Subgroup.map_mono (over_mono hp hvw)).trans (hfix x hx)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

def childGroup (e : T ≃* alternatingGroup Y) (y : Y) : Subgroup T :=
  (MulAction.stabilizer (alternatingGroup Y) y).comap e.toMonoidHom

def childEquiv (e : T ≃* alternatingGroup Y) (y : Y) :
    childGroup e y ≃* alternatingGroup (Fin (Nat.card Y - 1)) :=
  (MulEquiv.subgroupCongr (Subgroup.comap_equiv_eq_map_symm' e _)).trans
    ((e.symm.subgroupMap _).symm.trans (Alternating.stabilizerEquiv y))

def altSize (a : ℕ) : ℕ := Nat.card (alternatingGroup (Fin a))

theorem alt_twice {a : ℕ} (ha : 2 ≤ a) : 2 * altSize a = a.factorial := by
  have : Nontrivial (Fin a) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  rw [altSize, two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]

theorem factorial_lt_alt {a d : ℕ} (ha : 3 ≤ a) (hd : d < a) :
    d.factorial < altSize a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  apply lt_of_le_of_lt (Nat.factorial_le (Nat.le_of_lt_succ hd))
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  rw [alt_twice (by omega), Nat.factorial_succ]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)

theorem LocalAction.child_inactive (R : LocalAction D) [Finite G] {p : G →* T}
    (hp : Function.Surjective p) (i : G →* S) {V : Subgroup T} [Group.IsPerfect V]
    (hy : 7 ≤ Nat.card Y) (e : T ≃* alternatingGroup Y) (y : Y)
    (hv : ∀ a ∈ V, (e a).val y = y) (U : Finset X)
    (h : ∀ g, (e (p g)).val y = y → ∀ x, R.move (i g) x ∈ U ↔ x ∈ U)
    (hu : U.card < Nat.card Y - 1)
    (hl : ∀ x ∈ U, Nat.card (R.atSlot x).Q < altSize (Nat.card Y - 1)) :
    ∀ x ∈ U, (over hp V).map i ≤ D.idle x := by
  let b := childEquiv e y
  have h5 : 5 ≤ Nat.card (Fin (Nat.card Y - 1)) := by rw [Nat.card_fin]; omega
  have := alternatingGroup.isSimpleGroup h5
  have := Alternating.perfect h5
  have hs : IsSimpleGroup (childGroup e y) := b.isSimpleGroup
  have hp' : Group.IsPerfect (childGroup e y) :=
    perfect_image b.symm.toMonoidHom b.symm.surjective
  have he : Nat.card (childGroup e y) = altSize (Nat.card Y - 1) := Nat.card_congr b.toEquiv
  apply R.over_inactive hp i (W := childGroup e y) (fun a ha => hv a ha) U h
  · rw [he]
    exact factorial_lt_alt (by omega) hu
  · rwa [he]

end GI.Position
