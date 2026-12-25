module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Order
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Native
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Indices
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Intrinsic

@[expose] public section

/-!
# The cap and the prime of an active elementary section

The projective operators of the section form a basis of a full
matrix algebra. Thus no group order computation is needed to obtain
the transversal cap. Cauchy's theorem identifies the first prime
divisor of the cap with the exponent.
-/

namespace GI.Vector.Affine.Frame.Chief

open Module GI.ChiefStep GI.Vector.Coordinates

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (j : C.otherSlots)
    (ha : 2 ≤ C.nativeDim j.val)

include ha in
theorem section_size :
    Nat.card (sectionGroup (C.lower j.val).group (C.upper j.val).group) = C.nativeDim j.val ^ 2 := by
  let A := C.nativeAction j.val ha
  have hc := C.other_abelian j ha
  obtain ⟨r,hr,hp⟩ := Isotropic.prime_exponent (C.step j.val) hc
  have : Fact r.Prime := ⟨hr⟩
  have B : Isotropic.Chief A.τ r := ⟨isMulCommutative_iff.mp hc,hp,A.faithful,A.full⟩
  let _ := Fintype.ofFinite (sectionGroup (C.lower j.val).group (C.upper j.val).group)
  let : NeZero (C.nativeDim j.val) := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card,← finrank_eq_card_basis B.basis,Module.finrank_linearMap,
    finrank_pi,Fintype.card_fin,sq]

include ha in
theorem section_exponent :
    let r := Nat.minFac (C.nativeDim j.val ^ 2)
    r.Prime ∧ ∀ x : sectionGroup (C.lower j.val).group (C.upper j.val).group, x ^ r = 1 := by
  let r := Nat.minFac (C.nativeDim j.val ^ 2)
  have hr : r.Prime := Nat.minFac_prime (by nlinarith)
  have : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ Nat.card (sectionGroup (C.lower j.val).group (C.upper j.val).group) := by
    rw [C.section_size j ha]
    exact Nat.minFac_dvd _
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' r hd
  obtain ⟨s,hs,hp⟩ := Isotropic.prime_exponent (C.step j.val) (C.other_abelian j ha)
  have he : r ∣ s := hx ▸ orderOf_dvd_of_pow_eq_one (hp x)
  have eq := (Nat.prime_dvd_prime_iff_eq hr hs).mp he
  exact ⟨hr,fun y => (congrArg (y ^ ·) eq).trans (hp y)⟩

theorem section_model :
    letI : Fact (Nat.minFac (C.nativeDim j.val ^ 2)).Prime := ⟨(C.section_exponent j ha).1⟩
    Isotropic.Chief (C.nativeAction j.val ha).τ (Nat.minFac (C.nativeDim j.val ^ 2)) :=
  ⟨isMulCommutative_iff.mp (C.other_abelian j ha),(C.section_exponent j ha).2,
    (C.nativeAction j.val ha).faithful,(C.nativeAction j.val ha).full⟩

end GI.Vector.Affine.Frame.Chief
