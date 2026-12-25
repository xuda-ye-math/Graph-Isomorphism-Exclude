module

public import GITheory.Auxiliary.SingleExponential.Central.Lower

@[expose] public section

/-!
# Combining independent encodings on several orbits

One bit per binary digit distinguishes the summands. The remaining
basis is shared and may have a nontrivial permutation action.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Encoding

open Module

variable {F G Ω Q : Type} [Field F] [Group G] [Fintype Q] [DecidableEq Q]
    {U : Q → Type} [∀ q, AddCommGroup (U q)] [∀ q, Module F (U q)]
    {r : ℕ} (tag : Q → Fin r → Bool) (ht : Function.Injective tag)
    {ρ : RightAction G Ω} {ops : ∀ q, Ω → End F (U q)}

def mask (b : Fin r) : End F (∀ q, U q) where
  toFun x q := if tag q b then x q else 0
  map_add' x y := funext fun q => by cases e : tag q b <;> simp [e]
  map_smul' c x := funext fun q => by cases e : tag q b <;> simp [e]

def bundle (ops : ∀ q, Ω → End F (U q)) : Fin r ⊕ Ω → End F (∀ q, U q)
  | .inl b => mask tag b
  | .inr i => LinearMap.piMap fun q => ops q i

def piece (V : End F (∀ q, U q)) (q : Q) : End F (U q) :=
  (LinearMap.proj q).comp (V.comp (LinearMap.single _ _ q))

include ht in
omit [Fintype Q] in
theorem separate (V : End F (∀ q, U q))
    (h : ∀ b x, V (mask (F := F) (U := U) tag b x) = mask (F := F) tag b (V x))
    (q : Q) (x : U q) : V (Pi.single q x) = Pi.single q (piece V q x) := by
  funext p
  by_cases hp : p = q
  · subst p
    rw [Pi.single_eq_same]
    rfl
  rw [Pi.single_eq_of_ne hp]
  obtain ⟨b,hb⟩ := not_forall.mp (show ¬ ∀ b, tag p b = tag q b from
    fun h => hp (ht (funext h)))
  have he : mask (F := F) (U := U) tag b (Pi.single q x) =
      if tag q b then Pi.single q x else 0 := by
    funext u
    by_cases hu : u = q
    · subst u
      simp [mask,ite_apply]
    simp [mask,ite_apply,Pi.single_eq_of_ne hu]
  have e := congrFun (h b (Pi.single q x)) p
  rw [he] at e
  cases ha : tag p b <;> cases hc : tag q b <;> simp [ha,hc,mask] at hb e ⊢ <;>
    first | exact e | exact e.symm

include ht in
theorem bundle_iff (g : G) (V : End F (∀ q, U q)) :
    Intertwines (extra r ρ) (bundle tag ops) g V ↔
      ∃ M : ∀ q, End F (U q), V = LinearMap.piMap M ∧
        ∀ q, Intertwines ρ (ops q) g (M q) := by
  constructor
  · intro h
    have he := separate tag ht V (fun b => h (.inl b))
    have hv : V = LinearMap.piMap (piece V) := by
      apply LinearMap.pi_ext
      intro q x
      rw [he]
      funext p
      by_cases hp : p = q
      · subst p
        simp
      simp [Pi.single_eq_of_ne hp]
    refine ⟨_,hv,?_⟩
    rw [hv] at h
    intro q i x
    have e := congrFun (h (.inr i) (Pi.single q x)) q
    simpa [bundle,extra] using e
  rintro ⟨M,rfl,hm⟩ (b|i) x
  · funext q
    cases e : tag q b <;> simp [bundle,extra,mask,e]
  exact funext fun q => hm q i (x q)

end GI.Auxiliary.SingleExponential.Central.Encoding
