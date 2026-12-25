module

public import GITheory.LogSquared.Positions.MoveSeries
public import GITheory.LogSquared.Positions.Conjugacy

@[expose] public section

/-!
# Tracing an active simple section through any invariant flag
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}
open GI.Vector.Affine GI.Abelian.Types

variable {n : ℕ} (A : Flag ρ Y n)

/-- The first term meeting the upper space outside the lower one. -/
theorem crossing (h : U < W) :
    ∃ i : Fin n, W ⊓ A.term i.castSucc ≤ U ∧ ¬ W ⊓ A.term i.succ ≤ U := by
  by_contra! hn
  have he (i : Fin (n+1)) : W ⊓ A.term i ≤ U := by
    induction i using Fin.induction with
    | zero => rw [A.first,inf_bot_eq]; exact bot_le
    | succ j ih => exact hn j ih
  have := he (Fin.last n)
  rw [A.last,inf_top_eq] at this
  exact h.not_ge this

/-- Every test acting nontrivially on the chosen simple section remains
active on a single common step. We need no enumeration of isomorphism types. -/
theorem trace (h : Step ρ Y U W) :
    ∃ i : Fin n, ∀ H ≤ Y, Silent ρ H (A.term i.castSucc) (A.term i.succ) →
      Silent ρ H U W := by
  obtain ⟨i,ha,hb⟩ := crossing ρ Y A h.strict
  let P := W ⊓ A.term i.succ
  have hp : StableOn ρ Y P := h.large.inf (A.stable _)
  have he : U ⊔ P = W :=
    (h.adjacent _ (h.small.sup hp) le_sup_left (sup_le h.strict.le inf_le_left)).resolve_left
      (fun he => hb (le_sup_right.trans he.le))
  refine ⟨i,?_⟩
  intro H hH hs g hg x hx
  rw [← he] at hx
  obtain ⟨a,h₁,b,h₂,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,add_sub_add_comm]
  exact U.add_mem (U.sub_mem (h.small _ (hH hg) _ h₁) h₁)
    (ha ⟨W.sub_mem (h.large _ (hH hg) _ h₂.1) h₂.1,hs _ hg _ h₂.2⟩)

def Flag.move (g : G) (hg : g ∈ Subgroup.normalizer (Y : Set G)) : Flag ρ Y n where
  term i := (A.term i).map (ρ.act g)
  first := by rw [A.first,Submodule.map_bot]
  last := by rw [A.last,ρ.act_top]
  stable i := by
    rintro k hk _ ⟨x,hx,rfl⟩
    refine ⟨_,A.stable i (g*k*g⁻¹) ((hg k).mp hk) x hx,?_⟩
    rw [← ρ.act_mul,← ρ.act_mul,inv_mul_cancel_right]
  next i := Submodule.map_mono (A.next i)

theorem trace_conjugate (h : Step ρ Y U W) (g : G)
    (hg : g ∈ Subgroup.normalizer (Y : Set G)) :
    ∃ i : Fin n, ∀ H ≤ Y, ¬ Silent ρ H U W →
      ¬ Silent ρ (H.map (MulAut.conj g).toMonoidHom) (A.term i.castSucc) (A.term i.succ) := by
  obtain ⟨i,hi⟩ := trace ρ Y (A.move ρ Y g hg) h
  refine ⟨i,fun H hH hn hs => hn (hi H hH ?_)⟩
  rintro k hk _ ⟨x,hx,rfl⟩
  have hd := hs _ (Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hk) _ hx
  refine ⟨_,hd,?_⟩
  change ρ.act g (ρ.act (g*k*g⁻¹) x - x) = _
  rw [map_sub,← ρ.act_mul,inv_mul_cancel_right,ρ.act_mul]

end Movement

end GI.LogSquared.Positions
end

