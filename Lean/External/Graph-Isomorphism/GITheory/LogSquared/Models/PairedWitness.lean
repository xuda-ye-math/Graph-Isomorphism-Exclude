module

public import GITheory.LogSquared.Models.BlockDivisor

@[expose] public section

/-!
# A common special linear block in each of the four recognized families

Use the same embedded subgroup for characteristic divisibility and
cross-characteristic dimension bounds.
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

/-- A block on twice k coordinates, with its map to the actual simple quotient. -/
def PairedWitness (T F : Type) [Group T] [Field F] (m : ℕ) : Prop :=
  20 ≤ m ∧ ∃ k : ℕ, m ≤ 8*k ∧ ∃ u : SpecialLinearGroup (Pair k) F →* T,
    u.ker ≤ Subgroup.center _

theorem PairedWitness.divides [Finite T] [Finite F] {m : ℕ} (h : PairedWitness T F m) :
    Nat.card F ∣ Nat.card T := by
  obtain ⟨hm,k,hk,u,hu⟩ := h
  exact block_dvd hm hk u hu

section
variable {k m n : ℕ}

theorem linear_block
    (hm : 20 ≤ m) (hn : m ≤ 2*n)
    (p : SL(n,F) →* T) (hp : p.ker ≤ Subgroup.center _) : PairedWitness T F m := by
  obtain ⟨u, hu⟩ := pad F (show 2*(n/2) ≤ n by omega)
  exact ⟨hm,n/2,by omega,p.comp u,pull_center p hp u hu⟩

variable {Z : Type} [AddCommGroup Z] [Module F Z]
  [NeZero k]

theorem derived_block [Finite F] (hm : 20 ≤ m) (hmk : m ≤ 8*k) {σ : F ≃+* F}
    {G K : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)}
    (hg : Contains σ G) (hd : ⁅G,G⁆ ≤ K)
    (p : K →* T) (hp : p.ker ≤ Subgroup.center K) : PairedWitness T F m := by
  have h : Contains σ K := fun g => hd (hg.derived (.inl (by omega)) g)
  let f := (ClassicalGroup.block (ι := Pair k) σ Z).codRestrict K h
  have hf : Function.Injective f :=
    fun _ _ he => block_injective σ (congrArg Subtype.val he)
  exact ⟨hm,k,hmk,p.comp f,pull_center p hp f hf⟩

end

section

open GI.Hermitian in
theorem unitary_block [StarRing F] [Finite F] {I : Type} [Fintype I] [DecidableEq I]
    {z : F} (hz : star z ≠ z) (hm : 20 ≤ Nat.card I)
    (p : specialUnitaryGroup I F →* T)
    (hk : p.ker ≤ Subgroup.center (specialUnitaryGroup I F)) : PairedWitness T F (Nat.card I) := by
  let k := Nat.card I / 4
  let t := Nat.card I % 4
  have hn : Nat.card I = 4*k + t := by unfold k t; omega
  have ht : t ≤ 3 := by unfold t; omega
  have : NeZero k := ⟨by omega⟩
  let Z := Fin t → F
  let w : I ≃ Pair k ⊕ Pair k ⊕ Fin t := Fintype.equivOfCardEq (by
    simp only [Pair,Nat.card_sum,Nat.card_fin,← Nat.card_eq_fintype_card]
    omega)
  obtain ⟨α,ha⟩ := norm_neg_one hz
  obtain ⟨β,hb⟩ := trace_one hz
  let e := coordinates ha β w
  let B : Z → Z → F := pairing starRingAut
  let G := ClassicalGroup.unitary starRingAut (Pair k) B
  have hG : G = isometryGroup e := by
    have he : (fun x y => pairing starRingAut (e x) (e y)) =
        hermitian (ι := Pair k) starRingAut B :=
      funext fun x => funext fun y => standard ha hb w x y
    exact congrArg isometries he.symm
  let a := matrixEquiv e
  have hle : ⁅G,G⁆ ≤ GI.Hermitian.special e := hG.symm ▸ derived_le e
  exact derived_block hm (by omega : Nat.card I ≤ 8*k)
    (contains_unitary starRingAut B) hle (p.comp a.toMonoidHom) (central_comp a p hk)

open GI.Orthogonal Module in
theorem orthogonal_block [Finite F] {V : Type} [AddCommGroup V] [Module F V]
    [Finite V] {Q : QuadraticForm F V} (hQ : Q.radical = ⊥) (hm : 20 ≤ finrank F V)
    (p : omegaGroup Q →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (omegaGroup Q)) : PairedWitness T F (finrank F V) := by
  obtain ⟨k,_,Z,_,_,_,R,e,_,hn,ht,he⟩ := paired hQ (by omega)
  obtain ⟨L,q,hl,_,hc⟩ := pullback e he (le_refl (omegaGroup Q)) p hp hk
  exact derived_block hm (by omega : finrank F V ≤ 8*k) (contains_orthogonal R) hl q hc

end

section

open _root_.CFSG.Open GI.Simple.ClassicalBridge

variable [Finite F] {n p r : ℕ}

omit [Finite F] in
theorem block_sp (hn : 20 ≤ 2*n) (e : Central (StatedSp n F) ≃* T) :
    PairedWitness T F (2*n) := by
  obtain ⟨w,_⟩ := sp_equiv n F
  obtain ⟨f⟩ := change_cover e w.symm
  obtain ⟨π,_,hk⟩ := quotient f
  exact linear_block hn le_rfl (π.comp diagonalSp) (pull_center π hk.le _ diagonal_injective)

theorem block_su (hn : 20 ≤ n) (hp : p.Prime) (hr : 1 ≤ r)
    (hf : Nat.card F = (p^r)^2) (e : Central (StatedSU n (p^r) F) ≃* T) :
    PairedWitness T F n := by
  let _ := Fintype.ofFinite F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_card_eq_prime_pow
    (show Fintype.card F = p^(r*2) by rw [← Nat.card_eq_fintype_card,hf,pow_mul])
  let _ : StarRing F :=
    { star := iterateFrobenius F p r
      star_involutive := by
        intro x
        change (x ^ (p ^ r)) ^ (p ^ r) = x
        rw [← pow_mul,← pow_two,← hf,Nat.card_eq_fintype_card,FiniteField.pow_card]
      star_mul := fun x y => (map_mul (iterateFrobenius F p r) x y).trans (mul_comm _ _)
      star_add := map_add (iterateFrobenius F p r) }
  obtain ⟨z,hz⟩ := power_moved (hp.two_le.trans (Nat.le_self_pow (by omega) _)) hf
  obtain ⟨w,_⟩ := su_equiv n (show ∀ x : F, star x = x^(p^r) from fun _ => rfl)
  obtain ⟨f⟩ := change_cover e w.symm
  obtain ⟨π,_,hk⟩ := quotient f
  have hs := unitary_block (show star z ≠ z from hz) (by rwa [Nat.card_fin]) π hk.le
  rwa [Nat.card_fin] at hs

theorem block_omega (hn : 20 ≤ n) (A : Matrix (Fin n) (Fin n) F)
    (hr : (quadratic A).polarBilin.Nondegenerate)
    (e : Central (matrixOmega (value A)) ≃* T) : PairedWitness T F n := by
  let w := (columns.symm.subgroupMap _).trans (MulEquiv.subgroupCongr (omega_map (quadratic A)))
  obtain ⟨f⟩ := change_cover e ((MulEquiv.subgroupCongr (omega_value A)).trans w.symm)
  obtain ⟨π,hπ,hk⟩ := quotient f
  have hd : Module.finrank F (Fin n → F) = n := by rw [Module.finrank_pi,Fintype.card_fin]
  have hs := orthogonal_block (Height.OuterBudget.Quad.Levi.radical hr) (by rwa [hd]) π hπ hk.le
  rwa [hd] at hs

end

section
variable [DecidableEq T] {u : List T} [DecidableEq F] [Finite F]
    {s : CoverTable F} {b : Parameter} {t : Tag F b.m}

theorem Certified.field_block (hb : Fits u.length b)
    (hf : Nat.card F = b.p^b.a) (ht : Eligible b t) (h : Certified u s b t) :
    PairedWitness T F b.m := by
  have hm := hb.1
  cases t with
  | sl =>
    obtain ⟨e⟩ := Checked.equiv (show Checked u (special s b.m) from h)
    obtain ⟨p,_,hk⟩ := quotient e
    exact linear_block hm (by omega) p hk.le
  | sp =>
    obtain ⟨e⟩ := Checked.equiv (show Checked u (spTable s (b.m/2)) from h)
    change b.m = 2*(b.m/2) at ht
    have hw := block_sp (n := b.m/2) (by omega) e
    rwa [← ht] at hw
  | su =>
    obtain ⟨e⟩ := Checked.equiv
      (show Checked u (suTable s b.m (b.p^(b.a/2))) from h)
    change b.a = (b.a/2)*2 at ht
    have ha := hb.2.2.1
    exact block_su hm hb.2.1 (by omega) (by rw [← pow_mul,← ht,hf]) e
  | quad A =>
    obtain ⟨e⟩ := Checked.equiv (show Checked u (orthogonalTable s A) from h)
    exact block_omega hm A ht e

end

end GI.LogSquared.Models

