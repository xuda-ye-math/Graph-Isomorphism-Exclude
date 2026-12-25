module

public import GITheory.FPT.Ledger
public import GITheory.Abelian.Preliminary.Uniform
public import GITheory.Abelian.Heavy.Normalizer.Alternative

@[expose] public section

/-!
# Preliminary budgets on faithful irreducible images

Each price comes from a faithful irreducible representation of the
specified group. The normal-center argument pays for actual rounded
binary lengths without a factor involving the outer order constant.
-/

namespace GI.Abelian.Preliminary

open GI.Height GI.Linear Subgroup

def Admissible (K : Type) [Group K] (w : ℕ) : Prop :=
  ∃ (F V : Type) (_ : Field F) (_ : Finite F) (_ : AddCommGroup V)
    (_ : Module F V) (_ : Finite V) (σ : K →* (V ≃ₗ[F] V)),
    Function.Injective σ ∧ Irreducible σ ∧ Nat.card V ≤ 2^w

theorem admissible {F V K : Type} [Group K] [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Finite V] {σ : K →* (V ≃ₗ[F] V)} {w : ℕ}
    (hf : Function.Injective σ) (hi : Irreducible σ) (hw : Nat.card V ≤ 2^w) :
    Admissible K w :=
  ⟨F,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,σ,hf,hi,hw⟩

theorem Admissible.center {K : Type} [Group K] {w : ℕ}
    (p : Admissible K w) (E : Subgroup K) [E.Normal] :
    Nat.clog 2 (Nat.card (Subgroup.center E)) ≤ w := by
  obtain ⟨F,V,_,_,_,_,_,σ,hf,hi,hw⟩ := p
  exact Nat.clog_le_of_le_pow ((Heavy.Normalizer.normal_center hf hi E).trans hw)

variable {I : Type*} {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {v : I → ℕ} {c : ℕ}

theorem prices (bound : Simple.OuterOrder.{0} c) (p : ∀ i, Admissible (K i) (v i)) :
    Nonempty (Prices K v (291+4*c)) := by
  have row (i : I) : ∃ D, Heavy.Bounds (K i) D ((290+4*c)*v i) ∧
      0 < D ∧ Nat.log 2 D + (290+4*c)*v i ≤ (291+4*c)*v i := by
    obtain ⟨F,V,_,_,_,_,_,σ,hf,hi,hw⟩ := p i
    exact ⟨Nat.card V,Heavy.Normalizer.bounds bound hf hi hw,Nat.card_pos,
      Heavy.Normalizer.budget hw c⟩
  choose D hD hp hs using row
  exact ⟨⟨D,fun i => (290+4*c)*v i,hD,hp,hs⟩⟩

variable [Fintype I]

theorem total_le {a : I → ℕ} {k : ℕ} (h : ∀ i, a i ≤ k * v i) :
    total a ≤ k * total v := by
  rw [total,total,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

theorem small_ledger (bound : Simple.OuterOrder.{0} c)
    (p : ∀ i, Admissible (K i) (v i)) (h : ∀ i, ¬ success (K i)) :
    total (fun i => mass (K i)) ≤ 3*(291+4*c)*total v := by
  obtain ⟨r⟩ := prices bound p
  exact total_le (r.small h)

theorem large_ledger (bound : Simple.OuterOrder.{0} c)
    (p : ∀ i, Admissible (K i) (v i))
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] (h : ∀ i, Heavy.Accept (E i)) :
    total (fun i => mass (K i ⧸ E i)) + total (fun i => mass (center (E i))) ≤
      (291+4*c)*total v ∧
    total (fun i => Nat.clog 2 (Nat.card (center (E i)))) ≤ total v := by
  obtain ⟨r⟩ := prices bound p
  refine ⟨?_,Finset.sum_le_sum fun i _ => (p i).center (E i)⟩
  rw [total,total,← Finset.sum_add_distrib]
  exact total_le (r.large h)

theorem cap {x m : ℕ} (hc : c ≤ GI.CFSG.Scale.window)
    (hx : x ≤ 3*(291+4*c)*m) : x ≤ GI.CFSG.Scale.ledger*m :=
  hx.trans (Nat.mul_le_mul_right _ (GI.CFSG.Scale.ledger_triple hc))

theorem doubled {x m : ℕ} (hc : c ≤ GI.CFSG.Scale.window)
    (hx : x ≤ (291+4*c)*m) : 2*x ≤ GI.CFSG.Scale.ledger*m := by
  apply (Nat.mul_le_mul_left 2 hx).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (GI.CFSG.Scale.ledger_double hc)

end GI.Abelian.Preliminary
