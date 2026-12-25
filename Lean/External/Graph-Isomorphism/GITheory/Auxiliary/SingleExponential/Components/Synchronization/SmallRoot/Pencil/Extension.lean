module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Recenter
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Natural
public import GITheory.Auxiliary.SingleExponential.Operators.Rule

@[expose] public section

/-!
# Covariance on linear maps into the base corner

A pencil is linear for the subgroup fixing the center field. Its
argument motion extends to a semilinear action of the whole stabilizer.
Changing a representative acts semilinearly on both the input and
output, so the new map is again linear.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module
open GI.Auxiliary.Residue GI.FiniteAlgebra


variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {b i j k : I} {g h : G}
variable {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}
    {L : Place M b α o t}
variable {K D : Type} [Field K] [Algebra K (C b)] [AddCommGroup D]
    [Module K D] [Module F D]
    {R : Rule K (α.stabilizer o) D (C b) (C b)}

structure Extension (L : Place M b α o t) (R : Rule K (α.stabilizer o) D (C b) (C b)) where
  motion : LinearRight F (ρ.stabilizer b) D
  restrict : ∀ g d, motion.act (L.includeLabel g) d = R.action.act g d
  center : ∀ x, x ∈ Subalgebra.center F (C b) ↔ ∃ s, algebraMap K (C b) s = x
  scalar : ∀ (a : ρ.stabilizer b) (r : K), ∃ s,
    M.pull a.property (algebraMap K (C b) s) = algebraMap K (C b) r ∧
    ∀ d, motion.act a (r • d) = s • motion.act a d

namespace Extension

variable (E : Extension L R) (p q : Occurrence ρ b t i)

/-- The two field automorphisms cancel in the coordinate change. -/
def change (x : D →ₗ[K] C b) : D →ₗ[K] C b where
  toFun d := rebase M p q (x (E.motion.act (Place.shift p q) d))
  map_add' _ _ := by rw [map_add,map_add,map_add]
  map_smul' r d := by
    obtain ⟨s,hs,h⟩ := E.scalar (Place.shift p q) r
    have c := (E.center _).mpr ⟨s,rfl⟩
    rw [h,map_smul,Algebra.smul_def,map_mul,rebase_scalar M p q c,hs,
      RingHom.id_apply,Algebra.smul_def]

def relabel : (D →ₗ[K] C b) →+ (D →ₗ[K] C b) where
  toFun := E.change p q
  map_zero' := LinearMap.ext fun _ => map_zero (rebase M p q)
  map_add' x y := LinearMap.ext fun d => map_add (rebase M p q)
    (x (E.motion.act (Place.shift p q) d)) (y (E.motion.act (Place.shift p q) d))

variable {w : D} {hw : ∀ g, R.action.act g w = w}
    {Q : Question (R.anchor w hw)}

theorem intertwines (hw : ∀ g, R.action.act g w = w) :
    Intertwines (R.anchor w hw) (E.relabel p q) (rebase M p q) where
  left x a := LinearMap.ext fun d => map_mul (rebase M p q) a (x (E.motion.act (Place.shift p q) d))
  right x a := LinearMap.ext fun d => map_mul (rebase M p q) (x (E.motion.act (Place.shift p q) d)) a

theorem move_label (hw : ∀ g, R.action.act g w = w) (g : α.stabilizer o) (x : D →ₗ[K] C b) :
    E.relabel p q ((R.anchor w hw).ρ.act g x) =
      (R.anchor w hw).ρ.act (L.conjugate (Place.shift p q) g) (E.relabel p q x) := by
  ext d
  change rebase M p q
    (x (R.action.act g⁻¹ (E.motion.act (Place.shift p q) d))) =
    rebase M p q (x (E.motion.act (Place.shift p q)
      (R.action.act (L.conjugate (Place.shift p q) g)⁻¹ d)))
  rw [← E.restrict,← E.restrict,← E.motion.act_mul,← E.motion.act_mul,L.conjugate_inv]

theorem preserves (h : Natural Q) : Preserves Q (E.relabel p q) (rebase M p q) :=
  h _ _ (E.intertwines p q hw) _ _ (L.conjugate_val (Place.shift p q)) (E.move_label p q hw)

theorem move_chart (hw : ∀ g, R.action.act g w = w) (x : D →ₗ[K] C b) {e : ρ.act i g = j}
    {u : (C i)ˣ} {s s' : (C b)ˣ}
    (a : Aligned M p.atCenter e (L.next p e).atCenter u s)
    (a' : Aligned M q.atCenter e (L.next q e).atCenter u s') :
    (R.anchor w hw).move (L.name q.idx g) s' (E.relabel p q x) =
      E.relabel (L.next p e) (L.next q e) ((R.anchor w hw).move (L.name p.idx g) s x) := by
  apply LinearMap.ext
  intro d
  have eq : E.motion.act (Place.shift p q) (R.action.act (L.name q.idx g)⁻¹ d) =
      R.action.act (L.name p.idx g)⁻¹ (E.motion.act (Place.shift (L.next p e) (L.next q e)) d) := by
    rw [← E.restrict,← E.restrict,← E.motion.act_mul,← E.motion.act_mul,L.commute_inv p q e]
  change (s'⁻¹).val *
    (rebase M p q (x (E.motion.act (Place.shift p q)
      (R.action.act (L.name q.idx g)⁻¹ d))) * s'.val) =
    rebase M (L.next p e) (L.next q e)
      ((s⁻¹).val * (x (R.action.act (L.name p.idx g)⁻¹
        (E.motion.act (Place.shift (L.next p e) (L.next q e)) d)) * s.val))
  rw [eq,← mul_assoc,← mul_assoc]
  exact aligned_change a a' _

end Extension

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
