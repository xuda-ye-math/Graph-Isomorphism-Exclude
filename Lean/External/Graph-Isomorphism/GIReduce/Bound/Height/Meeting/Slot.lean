module

public import GIReduce.Bound.Height.Meeting.Generate

@[expose] public section

/-!
# Exact images of the common call

The slot at a row in the common call has precisely the original
common row image modulo its prescribed residual. This identity
transfers the local potential, cardinality and mass bounds.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)

def slot (i : Fin k) : x.P.read.ker →* T.Target :=
  T.quotient.comp (x.P.read.ker.subtype.comp (x.P.patch i))

theorem slot_conjugate (g : x.P.hull) (y : x.P.read.ker) (i : Fin k) :
    T.slot (x.P.rows (x.P.read g) i) (MulAut.conjNormal g y) =
      T.quotient g * T.slot i y * (T.quotient g)⁻¹ := by
  change T.quotient (x.P.patch _ _).val = _ * T.quotient (x.P.patch i y).val * _
  rw [x.P.patch_conj,MulAut.conjNormal_apply,map_mul,map_mul,map_inv]

theorem slot_iff (y : x.P.read.ker) (i : Fin k) :
    T.slot i y = 1 ↔ Copies.rows x.P y i ∈ T.removed i :=
  (QuotientGroup.eq_one_iff (x.P.patch i y).val).trans (T.patch_iff i y)

theorem slot_separate (y : x.P.read.ker) :
    (∀ i, T.slot i y = 1) ↔ T.quotient y.val = 1 :=
  (forall_congr' (T.slot_iff y)).trans ((T.denominator_iff y).symm.trans
    (QuotientGroup.eq_one_iff y.val).symm)

def atRow (i : Fin k) : x.P.read.ker →* T.Child i :=
  (Pi.evalMonoidHom T.Child i).comp T.record

theorem slot_kernel (i : Fin k) : (T.slot i).ker = (T.atRow i).ker :=
  Subgroup.ext fun y => (T.slot_iff y i).trans (QuotientGroup.eq_one_iff _).symm

theorem atRow_onto (i : Fin k) : Function.Surjective (T.atRow i) := by
  intro a
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (T.removed i) a
  obtain ⟨y,hy,_⟩ := Copies.single x.P i b
  exact ⟨y,congrArg (QuotientGroup.mk' (T.removed i)) hy⟩

def slotEquiv (i : Fin k) : (T.slot i).range ≃* T.Child i :=
  (QuotientGroup.quotientKerEquivRange (T.slot i)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (T.slot_kernel i)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (T.atRow_onto i)))

theorem slot_card (i : Fin k) : Nat.card (T.slot i).range ≤ Nat.card (x.Source i) := by
  rw [Nat.card_congr (T.slotEquiv i).toEquiv]
  exact Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)

variable [Finite Q]

theorem slot_mass (i : Fin k) : mass (T.slot i).range ≤ mass (x.Source i) := by
  rw [mass.congr (T.slotEquiv i)]
  exact (Nat.le_add_left _ _).trans_eq
    (mass.surjection (QuotientGroup.mk' (T.removed i)) (QuotientGroup.mk'_surjective _)).symm

theorem slot_cost {Φ : ℝ} (hp : T.Cheap Φ) (i : Fin k) (hn : Nontrivial (T.slot i).range) :
    potential (T.slot i).range + 1/64 ≤ Φ := by
  rw [potential.congr (T.slotEquiv i)]
  exact hp i (T.slotEquiv i).injective.nontrivial

end GI.Faithful.Linked.Presented.Cuts
