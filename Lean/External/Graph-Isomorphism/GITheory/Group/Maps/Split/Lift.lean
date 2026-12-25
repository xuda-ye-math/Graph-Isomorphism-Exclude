module

public import GITheory.Group.Maps.Split.Rebuild

@[expose] public section

/-!
# Exact recovery by paired sifting on split lists

The actual sifting implementation chooses the graph lift even when the
supplied list also contains independent kernel corrections. The proof
uses the order of the two domains in the base and the existing pruning
rule. No test for a trivial denominator is needed.
-/

namespace GI.Paired

open GI.Sift

variable {G H X Y : Type*} [Group G] [Group H] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] (ρ : RightAction G X) (σ : RightAction H Y)
  {f : H →* G} {s : List (G × H)}

namespace Split

theorem graph_strip (hs : Split f s) (ys : List Y) (p : G × H) :
    let r := (strip (action ρ σ) (ys.map Sum.inr) s p)⁻¹ * p
    r.1 = f r.2 := by
  induction ys generalizing s p with
  | nil =>
    rw [List.map_nil,strip,inv_mul_cancel]
    exact (map_one f).symm
  | cons y ys ih =>
    have h := ih (hs.fixing_split ρ σ y)
      (residual (action ρ σ) (.inr y) (orbitReps (action ρ σ) (.inr y) s) p)
    have hg := graph_mul h (hs.graph_representative ρ σ y p)
    rw [mul_assoc,residual,inv_mul_cancel_right] at hg
    rw [List.map_cons,strip]
    exact hg

end Split

variable (xs : List X) (ys : List Y) (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
  (hρ : Function.Injective ρ.toPerm) (hσ : Function.Injective σ.toPerm)

include hx hy hρ hσ

theorem lift_eq_of_split (hs : Split f s) (y : H) (hg : (f y,y) ∈ listGroup s) :
    lift ρ σ xs ys s y = f y := by
  have hb := base ρ σ xs ys hx hy hρ hσ (listGroup s)
  have hr : Split.RightBase σ ys (listGroup s) :=
    fun p _ h => σ.eq_of_act_eq hσ fun t => (h t (hy t)).trans (σ.act_one t).symm
  let p := recover (action ρ σ) (ys.map Sum.inr) (xs.map Sum.inl) s (1,y)
  have h₁ : p.1 = f p.2 := (hs.strong_split hb hr).graph_strip ρ σ ys (1,y)
  have he : ∀ t ∈ ys.map (Sum.inr (α := X)),
      (action ρ σ).act t p = (action ρ σ).act t (1,y) := by
    apply recover_agrees _ _ _ hb hg
    rw [List.forall_mem_map]
    exact fun _ _ => rfl
  have h₂ : p.2 = y := σ.eq_of_act_eq hσ fun t =>
    Sum.inr.inj (he _ (List.mem_map_of_mem (hy t)))
  exact h₁.trans (congrArg f h₂)

end GI.Paired
