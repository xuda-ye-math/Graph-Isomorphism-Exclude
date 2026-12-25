module

public import GITheory.LogSquared.Positions.DefectScalar

@[expose] public section

/-!
# The character map and its exact kernel, also on the zero module
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module
namespace Discrepancy
variable {F V D K : Type} [Field F] [AddCommGroup V] [Module F V] [Group D] [Group K]
    (A : ProjectiveRight F D V) (B : ProjectiveRight F K V)

structure Pair where
  hom : D →* (K →* Fˣ)
  rel : ∀ d k, Rel A B d k (hom d k)
  exact_one : ∀ d k, Rel A B d k 1 → hom d k = 1

def pair (h : Compatible A B) : Pair A B := by
  classical
  by_cases ht : Subsingleton V
  ·
    exact ⟨1,fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => rfl⟩
  · have : Nontrivial V := (subsingleton_or_nontrivial V).resolve_left ht
    let v (d : D) (k : K) := (h d k).choose
    have hv (d : D) (k : K) : Rel A B d k (v d k) := (h d k).choose_spec
    let χ (d : D) : K →* Fˣ := MonoidHom.mk' (v d) fun k l =>
      unique A B (hv d (k*l)) (second A B (hv d k) (hv d l))
    let f : D →* (K →* Fˣ) := MonoidHom.mk' χ fun g d =>
      MonoidHom.ext fun k => unique A B (hv (g*d) k) (first A B (hv g k) (hv d k))
    exact ⟨f,hv,fun d k he => unique A B (hv d k) he⟩

variable {A B} (P : Pair A B)

theorem Pair.kernel (d : D) :
    d ∈ P.hom.ker ↔ ∀ k x, A.act d (B.act k x) = B.act k (A.act d x) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hd k x
    have he := P.rel d k x
    rw [hd,MonoidHom.one_apply,Units.val_one,one_smul] at he
    exact he
  · intro he
    exact MonoidHom.ext fun k => P.exact_one d k (fun x => by
      rw [Units.val_one,one_smul,he])

end Discrepancy
end GI.LogSquared.Positions
end

