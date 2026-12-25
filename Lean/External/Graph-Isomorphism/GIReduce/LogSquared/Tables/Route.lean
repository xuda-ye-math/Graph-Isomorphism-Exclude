module

public import GIReduce.LogSquared.Tables.Fan

@[expose] public section

/-!
# Tabulation by the number of retained factors

The number of layers multiplies the budget for one level. In particular,
the children of two different tags can use exactly the same stored row.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable {X : Type} {E W h : ℕ} {D : Fin n → Set X}

inductive Route (μ : G →* L) (X : Type) (B E W V : ℕ) :
    {n : ℕ} → RightAction G (Fin n) → (Fin n → Set X) → ℕ → Type
  | root (α : RightAction G (Fin 1)) (D : Fin 1 → Set X) : Route μ X B E W V α D 0
  | step {n m l v h : ℕ} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
      {α : RightAction G (Fin l)} {β : RightAction G (Fin v)}
      {D : Fin l → Set X} {A : Fin v → Set X}
      (q : Layer ρ α) (p : Layer ρ σ) (r : Layer σ β)
      (cov : FiberCover (D ∘ q.parent) (A ∘ r.parent) p)
      (hf : μ.ker ≤ ρ.toPerm.ker) (S : ∀ a, Site (p.children a).action B E W)
      (limit : n ≤ V) (up : Route μ X B E W V β A h) :
      Route μ X B E W V α D (h+1)

def follow : {n h : ℕ} → {ρ : RightAction G (Fin n)} → {D : Fin n → Set X} →
    Route μ X B E W V ρ D h → Cells G n → Solver I (Answer G)
  | _, _, _, _, .root _ _, c => .done (shrink R (c 0 0))
  | _, _, _, _, .step q p r _ hf S _ up, c =>
    (fan R hg rels hr q p r hf S c).bind (follow up)

variable (P : Route μ X B E W V ρ D h) (c : Cells G n) (f : Reply I)

theorem follow_size : Compact s ((follow R hg rels hr P c).run f) := by
  induction P with
  | root => exact shrink_compact _ _
  | step q p r cov hf S limit up ih =>
    rw [follow,Query.run_bind]
    exact ih _

theorem follow_exact (test : X → G → Prop) (hc : Rectangle (entries c))
    (hv : Row.Rows μ.ker c) (ht : Checks test D ρ (entries c))
    (ha : Valid f (follow R hg rels hr P c)) :
    Exact ((follow R hg rels hr P c).run f) (Matches ρ (entries c)) := by
  induction P with
  | root α =>
    rw [follow,Query.run,Exact,shrink_exact]
    change entries c 0 0 = _
    ext g
    constructor
    · intro he i
      rw [Subsingleton.elim (α.act i g) 0,Subsingleton.elim i 0]
      exact he
    · intro he
      simpa only [Subsingleton.elim (α.act 0 g) 0] using he 0
  | step q p r cov hf S limit up ih =>
    rw [follow,valid_bind] at ha
    have he := fan_exact R hg rels hr q p r hf S c f test _ _ cov hc hv ht ha.1
    have hm := ih _ (he.symm ▸ parent_rectangle r _ (parent_rectangle p _ (leaves_rectangle q c hc)))
      (by rw [Row.Rows,he]; exact fan_stable q p r hf c hv)
      (by rw [he]; exact fan_checks q p r c test _ _ cov ht) ha.2
    rw [Exact,he,fan_matches] at hm
    rw [follow,Query.run_bind]
    exact hm

theorem follow_budget (hb : 1 ≤ B) :
    Budget B s (h*(V^2 * expense V E W)) f (follow R hg rels hr P c) := by
  induction P with
  | root => exact ⟨Nat.zero_le _,fun _ hj => False.elim (List.not_mem_nil hj)⟩
  | step q p r cov hf S limit up ih =>
    rw [follow,Nat.succ_mul,Nat.add_comm]
    apply budget_bind _ _ (ih _)
    have ha := fan_budget R hg rels hr q p r hf S c f hb
    have hn := Nat.pow_le_pow_left limit 2
    exact ⟨ha.1.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (p.parent_count.trans limit) 2)
      (Nat.add_le_add hn (Nat.mul_le_mul_left _ (Nat.add_le_add_right hn _)))),ha.2⟩

end GI.LogSquared.Star
