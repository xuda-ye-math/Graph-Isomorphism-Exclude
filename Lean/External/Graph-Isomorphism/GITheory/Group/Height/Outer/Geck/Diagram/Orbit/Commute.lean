module

public import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Basic
public import GITheory.Group.Height.Outer.Geck.Diagram.Commute
public import GITheory.Group.Height.Outer.Geck.Positive.Period

@[expose] public section

/-!
# Commutation on a simple orbit

Distinct members have zero pairing. Changing either sign preserves
this condition, so the root groups commute for all choices of signs.
Their Weyl words commute across distinct positions as well.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    {b : P.Base} {K : Type*} [Field K] {e : ℕ}
    (D : Diagram b) (i : b.support)

theorem orbit_base_val (n : ℕ) : ((D.base ^ n) i).val = (D.root ^ n) i.val := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,D.base_val,ih]

variable [Fintype ι]

theorem orbit_base_card : (D.base ^ (orbit D i.val).card) i = i :=
  Subtype.ext ((orbit_base_val D i _).trans (orbit_pow_card D i.val))

theorem orbit_base_ne {m n : ℕ} (hm : m < n) (hn : n < (orbit D i.val).card) :
    ((D.base ^ m) i).val ≠ ((D.base ^ n) i).val := by
  rw [orbit_base_val,orbit_base_val]
  exact mt (orbit_pow_inj D i.val (hm.trans hn) hn).mp hm.ne

variable [P.IsReduced] (h : TwistedType b e)

include h

theorem orbit_signed_pairing {m n : ℕ} (hm : m < n) (hn : n < (orbit D i.val).card)
    (s t : Bool) : P.pairing (source ((D.base ^ m) i) s) (source ((D.base ^ n) i) t) = 0 := by
  have he := orbit_base_ne D i hm hn
  rw [orbit_base_val,orbit_base_val] at he
  have hp := orbit_pairing_pair h D i.val m n he
  cases s <;> cases t <;> simp only [source, Bool.false_eq_true, ite_false, ite_true,
    P.pairing_reflectionPerm_self_left,P.pairing_reflectionPerm_self_right,
    orbit_base_val,hp,neg_zero]

theorem orbit_simple_commute {m n : ℕ} (hm : m < n) (hn : n < (orbit D i.val).card)
    (s t : Bool) (a c : K) :
    Commute (simpleElement ((D.base ^ m) i) s a) (simpleElement ((D.base ^ n) i) t c) := by
  have hp := orbit_signed_pairing D i h hm hn s t
  apply simple_commute
  · rintro ⟨j,hj⟩
    exact orthogonal_not_mixed h.vertex.1 hp 1 1 (by decide) (by decide) j
      (by simpa only [one_smul] using hj)
  intro he
  have hv := congrArg (P.coroot' (source ((D.base ^ n) i) t)) he
  rw [map_add,P.root_coroot'_eq_pairing,P.root_coroot'_eq_pairing,hp,
    P.pairing_same,map_zero] at hv
  omega

theorem orbit_weyl_commute {m n : ℕ} (hm : m < n) (hn : n < (orbit D i.val).card)
    (a c : Kˣ) : Commute (weyl ((D.base ^ m) i) a) (weyl ((D.base ^ n) i) c) := by
  have hw (s : Bool) (x : K) :
      Commute (simpleElement ((D.base ^ m) i) s x) (weyl ((D.base ^ n) i) c) :=
    ((orbit_simple_commute D i h hm hn s false x c.val).mul_right
      (orbit_simple_commute D i h hm hn s true x (-c.val⁻¹))).mul_right
      (orbit_simple_commute D i h hm hn s false x c.val)
  exact ((hw false a.val).mul_left (hw true (-a.val⁻¹))).mul_left (hw false a.val)

end GI.Geck.Bruhat

end
