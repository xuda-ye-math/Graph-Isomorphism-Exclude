module

public import GITheory.LogSquared.Models.IsometryCross

@[expose] public section

/-!
# All tags give scalar kernels and cross-characteristic lines
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open _root_.CFSG.Open GI.Simple.ClassicalBridge

variable {b : Parameter} [DecidableEq T] {u : List T} [DecidableEq F] [Finite F]

def Decoded (hu : ∀ x, x ∈ u) {G : Type} [Group G] [DecidableEq G]
    (w : CoverTable G) : Prop := ∃ e, w.result hu = some e

/-- The scalar test is for the same group used by the successful comparison.
The relation, section and all its fibers can be read using result_spec and sound. -/
def ScalarModel (hu : ∀ x, x ∈ u) (s : CoverTable F) (b : Parameter) :
    Tag F b.m → Prop
  | .sl => Decoded hu (special s b.m) ∧ ∀ g : SL(b.m,F),
      g ∈ Subgroup.center SL(b.m,F) ↔ ∃ c : F, c^(Fintype.card (Fin b.m)) = 1 ∧
        scalar (Fin b.m) c = g.val
  | .sp => Decoded hu (spTable s (b.m/2)) ∧ ScalarCenter (StatedSp (b.m/2) F)
  | .su => Decoded hu (suTable s b.m (b.p^(b.a/2))) ∧ ScalarCenter (StatedSU b.m (b.p^(b.a/2)) F)
  | .quad A => Decoded hu (orthogonalTable s A) ∧ ScalarCenter (matrixOmega (value A))

theorem dispatched [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (c : CoverFacts) (main : GI.CFSG) (hu : ∀ x, x ∈ u)
    (hb : Fits u.length b) (s : CoverTable F) (hf : Nat.card F = b.p^b.a)
    (t : Tag F b.m) (ht : Eligible b t) (h : Certified u s b t) :
    ScalarModel hu s b t ∧ CrossLines T b.p := by
  let _ : Fintype F := Fintype.ofList s.rows s.all
  have : Fact b.p.Prime := ⟨hb.2.1⟩
  have : CharP F b.p := charP_of_card_eq_prime_pow
    (show Fintype.card F = b.p^b.a by rwa [← Nat.card_eq_fintype_card])
  have hm := hb.1
  have ha := hb.2.2.1
  cases t with
  | sl =>
    obtain ⟨e,he⟩ := (special s b.m).result_some h hu
    exact ⟨⟨⟨e,he⟩,fun _ => Matrix.SpecialLinearGroup.mem_center_iff⟩,linear_cross c hm e (special s b.m)⟩
  | sp =>
    change b.m = 2*(b.m/2) at ht
    obtain ⟨e,he⟩ := (spTable s (b.m/2)).result_some h hu
    exact ⟨⟨⟨e,he⟩,catalogue_center (c.sp hf ha (by omega))⟩,
      symplectic_cross c main hf ha (by omega) e (spTable s (b.m/2))⟩
  | su =>
    change b.a = (b.a/2)*2 at ht
    have hq : Nat.card F = (b.p^(b.a/2))^2 := by rw [← pow_mul,← ht,hf]
    obtain ⟨e,he⟩ := (suTable s b.m (b.p^(b.a/2))).result_some h hu
    exact ⟨⟨⟨e,he⟩,catalogue_center (c.su hq (by omega) (by omega))⟩,
      unitary_cross c main hq (by omega) hm e (suTable s b.m (b.p^(b.a/2)))⟩
  | quad A =>
    obtain ⟨e,he⟩ := (orthogonalTable s A).result_some h hu
    exact ⟨⟨⟨e,he⟩,polar_center A hm ht⟩,orthogonal_cross main A hm ht e s⟩

end GI.LogSquared.Models

