module

public import GIReduce.Auxiliary.SingleExponential.Layers.Scan
public import GIReduce.Auxiliary.Radical.System
public import GITheory.Algebra.Finite.RadicalPowers

@[expose] public section

/-!
# Universal congruence tests in a fixed common algebra

The initial test works modulo the radical. At index i+1 the stored
assertion concerns the original target modulo the (i+1)-st power.
Only the local test needs a normalized target. Returning to the original
one after each step avoids a chain of changes of coordinates.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Layers

open Module GI.FiniteAlgebra GI.Auxiliary.Residue GI.Auxiliary.Radical

variable {F M G H : Type*} [Field F] [Ring M] [Algebra F M] [Group G] [Group H]
    (E : Family F G M) (B : Family F H M) (u : Mˣ)

def layer (i : ℕ) : Layer F M := ⟨E.coeff,B.coeff,i⟩

def system (i : ℕ) : (layer E B i).System G H := ⟨E,B,rfl,rfl⟩

def Covered : ℕ → Prop
  | 0 => True
  | i+1 => ∀ x, E.congruent B (layer E B i).before u x

theorem residue : Covered E B u 1 ↔ ∀ x, E.congruent B (bar F) u x := by
  have e (v w : M) : (layer E B 0).before v = (layer E B 0).before w ↔ bar F v = bar F w := by
    rw [(layer E B 0).before_eq,bar_eq]
    change v-w ∈ (Ring.jacobson M)^(1:ℕ) ↔ _
    rw [Submodule.pow_one]
  simp only [Covered,Family.congruent,e]

theorem sufficient {i : ℕ} (h : ∀ x, E.congruent B (layer E B i).after u x) :
    Covered E B u (i+2) := h

theorem necessary (h : ∀ x, E.equation B u x) (i : ℕ) : Covered E B u i := by
  cases i with
  | zero => trivial
  | succ i => exact fun x => E.necessary B _ (h x)

theorem complete [Module.Finite F M] {n : ℕ} (hn : finrank F M ≤ n+1)
    (all : Covered E B u (n+1)) : ∀ x, E.equation B u x := by
  have zero : (layer E B n).I ≤ ⊥ :=
    (Ideal.pow_le_pow_right hn).trans (jacobson_pow F M).le
  intro x
  obtain ⟨p,v,hp,hv,eq⟩ := all x
  have he : p = v*u := Units.ext (sub_eq_zero.mp
    (Ideal.mem_bot.mp (zero ((layer E B n).before_eq.mp eq))))
  exact ⟨p,hp,by rwa [he,mul_inv_cancel_right]⟩

variable {Z : Type*} {n : ℕ}

def tower (first : Trial Z (∀ x, E.congruent B (bar F) u x))
    (next : ∀ i, i < n → Covered E B u (i+1) →
      Trial Z (∀ x, E.congruent B (layer E B i).after u x)) :
    Scan Z (n+1) (Covered E B u) where
  start := trivial
  test
    | 0, _, _ =>
      match first with
      | .stop z => .stop z
      | .pass h => .pass ((residue E B u).mpr h)
    | i+1, hi, all => next i (Nat.lt_of_succ_lt_succ hi) all

variable [Finite M] [DecidableEq F] {p k m l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F M)
    (x : Basis (Fin m) F E.coeff) (y : Basis (Fin l) F B.coeff)
    (i : ℕ) (all : Covered E B u (i+1))

def origin : E.Origin B u (layer E B i).before :=
  E.origin B u _ d (Layer.System.currentBasis (L := layer E B i) d b).2 x y (all 1)

def target : (layer E B i).Target :=
  ⟨(origin E B u d b x y i all).target,(origin E B u d b x y i all).normalized⟩

theorem aligned (a : G × H) :
    E.congruent B (layer E B i).before (target E B u d b x y i all).u a := by
  let : Finite (M ⧸ (layer E B i).I) :=
    Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective F _)
  exact ((origin E B u d b x y i all).all_iff _ a).mpr (all a)

def lifts := (system E B i).start d b x y (target E B u d b x y i all)
  (aligned E B u d b x y i all)

theorem advance (a : G × H) :
    E.congruent B (layer E B i).after u a ↔
      (lifts E B u d b x y i all).exact (target E B u d b x y i all) a := by
  let : Finite (M ⧸ (layer E B i).K) :=
    Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective F _)
  exact ((origin E B u d b x y i all).all_iff (layer E B i).after a).symm.trans
    ((system E B i).step d b x y _ (aligned E B u d b x y i all) a)

end GI.Auxiliary.SingleExponential.Layers
