module

public import GIReduce.Table.Primitive.Reduction

@[expose] public section

/-!
# Changing cost annotations without changing the table dialogue

Only the auxiliary bound and operation exponent enter the outer
algorithm. Replacing the three local price monomials leaves all queries,
their precise order, every charge and the final answer unchanged.
-/

namespace GI.Quartic.Table

open GI.Bound GI.Tables GI.Faithful

variable {d s k n m : ℕ} {r : Rates} {G : Type} [Group G]
    (R : Numbered d s G) (t : Tables.Input G)
    (hd : 1 ≤ d) (M : PrimitiveService r d k) (u : Prices)

def reprice : PrimitiveService {r with localPrice := u} d k where
  expand U w x := M.expand U w x

theorem reprice_correct : (reprice M u).Correct ↔ M.Correct := Iff.rfl

private theorem conjunction (xs : List (Tables.Answer G)) :
    Listed.conjunction R {r with localPrice := u} t hd xs =
      Listed.conjunction R r t hd xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Listed.conjunction, Listed.conjunction, ih]
    rfl

variable {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (p : Layer ρ σ) (c : Cells G n)
    (hn : n ≤ t.rows) (hp : ∀ a, (p.children a).action.Primitive)

private theorem resolve (i j : Fin m) :
    p.resolve R i j c t hd hn (hp i) (reprice M u) =
      p.resolve R i j c t hd hn (hp i) M := by
  have trial (z : G) : p.trial R i c z {r with localPrice := u} t hd =
      p.trial R i c z r t hd := by
    funext y
    exact conjunction R t hd u _
  unfold Layer.resolve
  split
  · rfl
  split
  · rfl
  unfold Layer.dispatch
  split
  · unfold Layer.listed
    rw [trial]
    rfl
  · rfl

private theorem advance :
    p.advance R c t hd hn hp (reprice M u) = p.advance R c t hd hn hp M := by
  have h : p.visit R c t hd hn hp (reprice M u) = p.visit R c t hd hn hp M :=
    funext fun ij => resolve R t hd M u p c hn hp ij.1 ij.2
  unfold Layer.advance
  rw [h]

private theorem hierarchy (H : Hierarchy ρ) :
    H.run R t hd (reprice M u) hn c = H.run R t hd M hn c := by
  induction H with
  | single => rfl
  | layer p hp _ _ ih =>
    rw [Hierarchy.run, Hierarchy.run, advance]
    congr 1
    funext y
    exact ih _ _

private theorem loop (f : Orbit.Family r R t) (idx : List (Fin t.rows)) (z : Tables.Answer G) :
    Orbit.loop (r := {r with localPrice := u}) hd f idx z = Orbit.loop hd f idx z := by
  induction idx generalizing z with
  | nil => rfl
  | cons i l ih =>
    rw [Orbit.loop, Orbit.loop]
    congr 1
    funext y
    exact ih y

theorem reprice_program : (reprice M u).program hd R t = M.program hd R t := by
  have calls : (reprice M u).orbitCalls hd R t = M.orbitCalls hd R t := by
    funext i
    simp only [PrimitiveService.orbitCalls, hierarchy]
  unfold PrimitiveService.program Orbit.combine
  rw [calls, loop]

end GI.Quartic.Table
