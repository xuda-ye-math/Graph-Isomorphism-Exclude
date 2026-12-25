module

public import GITheory.LogSquared.Models.Involution
public import GITheory.LogSquared.Models.MatrixMap
public import GITheory.LogSquared.Models.Families

@[expose] public section

/-!
# Presentations in the exact groups used by the fourth-power constructions
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open _root_.CFSG.Open

abbrev Central (G : Type) [Group G] := G ⧸ Subgroup.center G

theorem change_cover {G H : Type} [Group G] [Group H]
    (e : Central G ≃* T) (u : G ≃* H) : Nonempty (Central H ≃* T) :=
  ⟨(QuotientGroup.congr _ _ u.symm (Subgroup.map_center_eq u.symm)).trans e⟩

/-- Each model records the characteristic and field size. The order of the
matrix field in the unitary case is the square of the displayed parameter. -/
inductive Named (T : Type) [Group T] : Prop where
  | linear {n p r : ℕ} {F : Type} [Field F] [Finite F] [Fact p.Prime] [CharP F p]
      (hr : 1 ≤ r) (hf : Nat.card F = p^r) (e : PSL(n+2,F) ≃* T)
      (sizes : Sizes T F (n+2))
  | symplectic {n p r : ℕ} {F : Type} [Field F] [Finite F] [Fact p.Prime] [CharP F p]
      (hr : 1 ≤ r) (hf : Nat.card F = p^r) (e : Central (StatedSp n F) ≃* T)
      (sizes : Sizes T F (2*n))
  | unitary {n p r : ℕ} {F : Type} [Field F] [Finite F] [Fact p.Prime] [CharP F p]
      (hr : 1 ≤ r) (hf : Nat.card F = (p^r)^2) (e : Central (StatedSU n (p^r) F) ≃* T)
      (sizes : Sizes T F n)
  | orthogonal {p r : ℕ} {F V : Type} [Field F] [Finite F] [Fact p.Prime] [CharP F p]
      [AddCommGroup V] [Module F V] [Finite V] (hr : 1 ≤ r) (hf : Nat.card F = p^r)
      (Q : QuadraticForm F V) (polar : Q.polarBilin.Nondegenerate)
      (e : Central (Orthogonal.omegaGroup Q) ≃* T) (sizes : Sizes T F (Module.finrank F V))

theorem characteristic (F : Type) [Field F] [Finite F] :
    ∃ p : ℕ, Fact p.Prime ∧ CharP F p := by
  let p := ringChar F
  let : CharP F p := ringChar.charP _
  let : NeZero p := ⟨CharP.char_ne_zero_of_finite F _⟩
  exact ⟨p, CharP.char_is_prime_of_pos F p, inferInstance⟩

theorem Large.named (h : Large T) : Named T := by
  cases h with
  | @linear n F _ _ e hs =>
    obtain ⟨p,_,_⟩ := characteristic F
    obtain ⟨r,hr,hf⟩ := field_order F p
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by have := hs.dimension; omega)
    exact .linear hr hf e hs
  | @symplectic n F _ _ e hs =>
    obtain ⟨p,_,_⟩ := characteristic F
    obtain ⟨r,hr,hf⟩ := field_order F p
    obtain ⟨u,_⟩ := sp_equiv n F
    obtain ⟨w⟩ := change_cover e u
    exact .symplectic hr hf w hs
  | @unitary n F _ _ _ hz e hs =>
    obtain ⟨p,_,_⟩ := characteristic F
    obtain ⟨z,hz⟩ := hz
    obtain ⟨r,hr,hf,hpow⟩ := unitary_field p hz
    obtain ⟨u,_⟩ := su_equiv n hpow
    obtain ⟨w⟩ := change_cover e u
    exact .unitary hr hf w hs
  | @orthogonal F V _ _ _ _ _ Q _ hb e hs =>
    obtain ⟨p,_,_⟩ := characteristic F
    obtain ⟨r,hr,hf⟩ := field_order F p
    exact .orthogonal hr hf Q hb e hs

end GI.LogSquared.Models

