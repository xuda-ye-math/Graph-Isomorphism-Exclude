module

public import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Root

@[expose] public section

/-!
# Reading individual components of an orbit word

Every simple factor changes just its own Cartan row among the Cartan
rows. Moving that factor to the right end by commutation lets the
matrix entry on the signed opposite column recover its parameter.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    {b : P.Base} {K : Type*} [Field K] [Fintype ι] [P.IsReduced] {e : ℕ}

def simpleParam (i : b.support) (s : Bool) (g : Rep b K) : K :=
  matrix g (.inl i) (.inr (source i (!s)))

theorem simpleParam_element (i : b.support) (s : Bool) (a : K) :
    simpleParam i s (simpleElement i s a) = a := by
  have he := simpleElement_entry i s a
  rw [Matrix.sub_apply,Matrix.one_apply_ne (by simp),sub_zero] at he
  exact he

theorem simpleParam_mul {i j : b.support} (h : i ≠ j) (s t : Bool) (a : K) (g : Rep b K) :
    simpleParam i s (simpleElement j t a * g) = simpleParam i s g := by
  rw [simpleParam,simpleParam,matrix_apply,matrix_apply,mul_apply_eq_comp]
  cases t
  · simp [simpleElement,positive_left,h]
  simp [simpleElement,negative_left,h]

variable (h : TwistedType b e) (D : Diagram b) (σ : RingAut K) (i : b.support) (s : Bool)

def orbitSequence (f : ℕ → K) (d : ℕ) : Rep b K :=
  orbitProduct d (fun n => simpleElement ((D.base ^ n) i) s (f n))

theorem orbitSequence_succ (f : ℕ → K) (d : ℕ) :
    orbitSequence D i s f (d+1) = orbitSequence D i s f d * simpleElement ((D.base ^ d) i) s (f d) :=
  orbitProduct.succ d _

theorem simpleParam_prefix (f : ℕ → K) {m n : ℕ} (hm : m ≤ n) (hn : n < (orbit D i.val).card)
    (g : Rep b K) : simpleParam ((D.base ^ n) i) s (orbitSequence D i s f m * g) =
      simpleParam ((D.base ^ n) i) s g := by
  induction m generalizing g with
  | zero => rw [orbitSequence,orbitProduct.zero,one_mul]
  | succ m ih =>
    rw [orbitSequence_succ,mul_assoc,ih (Nat.le_of_succ_le hm)]
    exact simpleParam_mul (fun he => orbit_base_ne D i hm hn (congrArg Subtype.val he.symm)) _ _ _ _

include h

theorem orbitSequence_entry (f : ℕ → K) {d n : ℕ} (hd : d ≤ (orbit D i.val).card) (hn : n < d) :
    simpleParam ((D.base ^ n) i) s (orbitSequence D i s f d) = f n := by
  induction d with
  | zero => omega
  | succ d ih =>
    have hd' : d < (orbit D i.val).card := hd
    rw [orbitSequence_succ]
    by_cases he : n = d
    · subst n
      rw [simpleParam_prefix D i s f le_rfl hd',simpleParam_element]
    have hc : Commute (orbitSequence D i s f d) (simpleElement ((D.base ^ d) i) s (f d)) :=
      (orbitProduct.commute d _ _ (fun _ hm =>
        (orbit_simple_commute D i h hm hd' s s _ _).symm)).symm
    have hn' : n < d := by omega
    have hne : (D.base ^ n) i ≠ (D.base ^ d) i :=
      fun heq => orbit_base_ne D i hn' hd' (congrArg Subtype.val heq)
    rw [hc.eq,simpleParam_mul hne,ih hd'.le hn']

theorem simpleOrbit_entry (a : orbitField D σ i) :
    simpleParam i s (simpleOrbit D σ i s a) = a.val := by
  have he := orbitSequence_entry h D i s (fun n => (σ ^ n) a.val) le_rfl (orbit_card_pos D i.val)
  rw [pow_zero,pow_zero] at he
  exact he

theorem simpleOrbit_injective : Function.Injective (simpleOrbit D σ i s) :=
  fun a c he => Subtype.ext
    ((simpleOrbit_entry h D σ i s a).symm.trans ((congrArg (simpleParam i s) he).trans
      (simpleOrbit_entry h D σ i s c)))

end GI.Geck.Bruhat

end
