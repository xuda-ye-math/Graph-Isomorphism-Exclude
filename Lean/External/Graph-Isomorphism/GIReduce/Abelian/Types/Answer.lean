module

public import GIReduce.Abelian.Types.PatchList
public import GITheory.Abelian.Types.Completion

@[expose] public section

/-!
# The independent vector answer

The lifting procedure operates on a raw projected answer. It works over
the original group and top presentations. It never enumerates vectors
or the elements of the enlarged group.
-/

namespace GI.Abelian.Types.Projection.Recovery

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    {p : Projection H Q} (L : p.Recovery) (ρ : LinearRight F G V)

variable (M : Index ρ H → Index ρ H → Option (GeneratorCoset G))
    (x y : V)

variable [Finite V] [Fintype (Index ρ H)]

def lift (q : Q) : p.enlarged ρ :=
  p.stitch ρ q (fun a => L.select (chosen p ρ M q a) q)
    (fun a => L.selected_top (chosen p ρ M q a) q)

theorem lift_top (q : Q) : p.top ρ (L.lift ρ M q) = q := rfl

theorem lift_mem (h : Exact ρ M x y) {q : Q}
    (hq : q ∈ Matches (p.labels ρ) (p.projected ρ x y)) :
    L.lift ρ M q ∈ p.seek ρ x y := by
  rw [lift,p.stitch_iff]
  intro a
  rw [← h]
  exact L.selected (by rw [h]; exact hq a)

variable [DecidableEq (Index ρ H)] (rows : List (Index ρ H))
    (t : Option (GeneratorCoset Q))

def answer : Option (GeneratorCoset (p.enlarged ρ)) :=
  t.map fun c => complete c (L.lift ρ M) (L.patches ρ M rows c.rep)

theorem answer_length (m n : ℕ)
    (h : ∀ a b u, M a b = some u → u.generators.length ≤ m)
    (ht : ∀ c, t = some c → c.generators.length ≤ n)
    (u : GeneratorCoset (p.enlarged ρ)) (hu : L.answer ρ M rows t = some u) :
    u.generators.length ≤ n + rows.length * (m + L.extra) := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [completion_length]
  exact Nat.add_le_add (ht c hc) (L.patches_length ρ M rows c.rep m h)

theorem answer_eq (h : Exact ρ M x y) (hr : ∀ a, a ∈ rows)
    (ht : (GeneratorCoset.interpret t).solutions = p.top ρ '' p.seek ρ x y) :
    (GeneratorCoset.interpret (L.answer ρ M rows t)).solutions = p.seek ρ x y := by
  cases t with
  | none =>
    symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact Set.notMem_empty _ (ht.ge ⟨z,hz,rfl⟩)
  | some c =>
    have ht' : c.solutions = Matches (p.labels ρ) (p.projected ρ x y) :=
      ht.trans (p.projection_eq ρ x y)
    exact completion c (L.lift ρ M) _ (p.top ρ) (p.linear ρ).vectors x y ht
      (fun q hq => ⟨L.lift_top ρ M q,L.lift_mem ρ M x y h (ht'.le hq)⟩)
      (L.patches_eq ρ M x y rows c.rep h (ht'.le (mem_rightSet_self _ _)) hr)

end GI.Abelian.Types.Projection.Recovery
