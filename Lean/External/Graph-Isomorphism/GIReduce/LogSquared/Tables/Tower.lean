module

public import GIReduce.LogSquared.Tables.Matrix

@[expose] public section

/-!
# All stars of a refinement, from the leaves to the root

Consecutive levels are arbitrary equivariant surjections. Primitivity
is unnecessary. Tabulate a pair exactly once, then continue in the
original group with the stored answers.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)

inductive Tower (B V : ℕ) : {n : ℕ} → RightAction G (Fin n) → Type
  | root (ρ : RightAction G (Fin 1)) : Tower B V ρ
  | step {n m : ℕ} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
      (p : Layer ρ σ) (limit : Limits B V p) (decrease : m < n)
      (upper : Tower B V σ) : Tower B V ρ

def climb : {n : ℕ} → {ρ : RightAction G (Fin n)} → Tower B V ρ →
    μ.ker ≤ ρ.toPerm.ker → Cells G n → Solver I (Answer G)
  | _, _, .root _, _, c => .done (c 0 0)
  | _, _, .step p h _ up, hf, c =>
    (matrix fun i => pair R hg rels hr p h i hf c).bind (climb up (Row.parent_fixed p hf))

variable (T : Tower B V ρ) (hf : μ.ker ≤ ρ.toPerm.ker) (c : Cells G n) (f : Reply I)

theorem climb_size (hs : SmallCells s c) :
    Compact s ((climb R hg rels hr T hf c).run f) := by
  induction T with
  | root => exact hs _ _
  | step p h _ up ih =>
    rw [climb,Query.run_bind]
    exact ih _ _ (matrix_size _ f (fun i j => pair_size R hg rels hr p h i hf c j f))

/-- The first layer enforces the actual movement of every child.
The input cells need not impose those movements themselves. -/
theorem parent_rectangle (p : Layer ρ σ) (U : Table G (Fin n)) (hu : Rectangle U) :
    Rectangle (p.table U) := by
  let V : Table G (Fin n) := fun i j => U i j ∩ {g | ρ.act i g = j}
  have hc : Compatible ρ V :=
    ⟨fun _ _ _ h => h.2,fun _ _ _ _ _ _ _ x y z =>
      ⟨hu x.1 y.1 z.1,ρ.act_ternary x.2 y.2 z.2⟩⟩
  have he : p.table U = p.table V := by
    funext a b
    ext g
    rw [p.table_iff,p.table_iff]
    exact ⟨fun h => ⟨h.1,fun i hi => ⟨h.2 i hi,rfl⟩⟩,fun h => ⟨h.1,fun i hi => (h.2 i hi).1⟩⟩
  rw [he]
  exact (p.compatible hc).ternary

theorem climb_exact (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (h : Valid f (climb R hg rels hr T hf c)) :
    Exact ((climb R hg rels hr T hf c).run f) (Matches ρ (entries c)) := by
  induction T with
  | root ρ =>
    change entries c 0 0 = _
    ext g
    constructor
    · intro he i
      rw [Subsingleton.elim (ρ.act i g) 0,Subsingleton.elim i 0]
      exact he
    · intro he
      simpa only [Subsingleton.elim (ρ.act 0 g) 0] using he 0
  | step p lim _ up ih =>
    rw [climb,valid_bind] at h
    have he := matrix_exact _ f (p.table (entries c))
      (fun i j => pair_exact R hg rels hr p lim i hf c j f hc hv) h.1
    have hs : Row.Rows μ.ker ((matrix fun i => pair R hg rels hr p lim i hf c).run f) := by
      rw [Row.Rows,he]
      exact hv.layer p hf
    have hu := ih _ _ (he.symm ▸ parent_rectangle p _ hc) hs h.2
    rw [Exact,he,p.solutions] at hu
    rw [climb,Query.run_bind]
    exact hu

theorem climb_budget : Budget B s (n^3) f (climb R hg rels hr T hf c) := by
  induction T with
  | root => exact ⟨Nat.zero_le _,fun _ hj => False.elim (List.not_mem_nil hj)⟩
  | @step n m _ _ p lim h up ih =>
    rw [climb]
    have hx := matrix_budget (fun i => pair R hg rels hr p lim i hf c) f
      (fun i j => pair_budget R hg rels hr p lim i hf c j f)
    have hu := budget_bind f (y := climb R hg rels hr up (Row.parent_fixed p hf)) hx (ih _ _)
    have hl : m^2 + m^3 ≤ n^3 := by
      refine le_trans ?_ (Nat.pow_le_pow_left (show m + 1 ≤ n from h) 3)
      nlinarith
    exact ⟨hu.1.trans hl,hu.2⟩

end GI.LogSquared.Star
