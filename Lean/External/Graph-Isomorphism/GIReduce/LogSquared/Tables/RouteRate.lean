module

public import GIReduce.LogSquared.Tables.Route

@[expose] public section

/-!
# Polynomial number of questions for a bounded route

At most t rows, 2^k subsets and k tags per subset fit within t cubed
when 2^k ≤ t. The exponent below keeps the two index bounds independent.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable {X : Type} {E W h : ℕ} {D : Fin n → Set X}

def routePower (a b : ℕ) :=
  1 + (3*2 + (max (3*2) (b + (max (3*2) (a*3) + 1)) + 1))

theorem route_count {a b : ℕ} (hh : 2^h ≤ n) (hv : V ≤ (n+2)^3)
    (he : E ≤ (n+2)^a) (hw : W ≤ (n+2)^b) :
    h * (V^2 * expense V E W) ≤ (n+2)^(routePower a b) := by
  have hn : 2 ≤ n+2 := by omega
  have ht : h ≤ n+2 := (Nat.lt_two_pow_self (n := h)).le.trans
    (hh.trans (Nat.le_add_right _ _))
  have hx : V^2 ≤ (n+2)^(3*2) := (Nat.pow_le_pow_left hv _).trans_eq (pow_mul _ _ _).symm
  have hy : E^3 ≤ (n+2)^(a*3) := (Nat.pow_le_pow_left he _).trans_eq (pow_mul _ _ _).symm
  exact Tables.Size.mul (Tables.Size.one ht) (Tables.Size.mul hx
    (Tables.Size.plus hn hx (Tables.Size.mul hw (Tables.Size.plus hn hx hy))))

def points (n : ℕ) : Fin n → Set (Fin n) := fun i => {i}

variable (P : Route μ (Fin n) B E W V ρ (points n) h) (c : Cells G n) (f : Reply I)

theorem permuted {a b e : ℕ} (hh : 2^h ≤ n) (hv : V ≤ (n+2)^3)
    (he : E ≤ (n+2)^a) (hw : W ≤ (n+2)^b) (hb : 1 ≤ B) (hd : B ≤ (d+2)^e)
    (hc : Rectangle (entries c)) (hs : Row.Rows μ.ker c) :
    let x := follow R hg rels hr P c
    Budget ((d+2)^e) s ((n+2)^(routePower a b)) f x ∧ Compact s (x.run f) ∧
      (Valid f x → Exact (x.run f) (Matches ρ (entries c))) := by
  have ht := follow_budget R hg rels hr P c f hb
  refine ⟨⟨ht.1.trans (route_count hh hv he hw),?_⟩,follow_size R hg rels hr P c f,?_⟩
  · intro j hj
    exact I.mono hd (ht.2 j hj)
  apply follow_exact R hg rels hr P c f (fun i g => g ∈ entries c i (ρ.act i g)) hc hs
  intro i g
  simp only [points,Set.mem_singleton_iff,forall_eq]

end GI.LogSquared.Star
