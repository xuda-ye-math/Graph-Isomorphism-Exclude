module

public import GIReduce.LogSquared.Tables.Child

@[expose] public section

/-!
# One reachable tagged pair

If the source has r children, restrict exactly r squared entries.
The outer labels of the transitive subgroup are taken only after
restriction, on this smaller action.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable {E W : ℕ} (p : Layer ρ σ) (a : Fin m) (hf : μ.ker ≤ ρ.toPerm.ker)
    (c : Cells G n) (u : G) (f : Reply I)
variable (S : Site (p.children a).action B E W)

def expense (n E W : ℕ) := n^2 + W*(n^2 + E^3)

theorem enter_budget (hb : 1 ≤ B) :
    Budget B s (expense n E W) f (enter R hg rels hr p a hf c u S) := by
  have hx := matrix_budget (fun i j : (p.children a).Index =>
    slice R hg rels hr ρ σ a c u ((p.children a).atRow i) ((p.children a).atRow j))
    f (fun i j => slice_budget R hg rels hr ρ σ a c u f _ _ hb)
  have hn := Nat.pow_le_pow_left (p.count_le a) 2
  unfold enter expense
  apply budget_bind
  · exact ⟨hx.1.trans hn,hx.2⟩
  rw [Budget,Query.requests_bind,Query.requests,List.append_nil]
  have he := factor_trace (Scope.stabilizer R σ a).base (hg.pull (σ.stabilizer a).subtype) _ (childRels_eq rels hr p a hf)
    _ S.part (Row.child_fixed p a hf) S.point S.transitive S.refinement
    ((childCells R hg rels hr p a c u).run f) f hb
  exact ⟨he.1.trans (Nat.mul_le_mul S.outer (Nat.add_le_add_right hn _)),he.2⟩

theorem enter_size : Compact s ((enter R hg rels hr p a hf c u S).run f) := by
  rw [enter,Query.run_bind,Query.run_bind,Query.run,restore]
  apply shift_compact
  apply Scope.send_compact
  exact solve_size (Scope.stabilizer R σ a).base (hg.pull (σ.stabilizer a).subtype) _ (childRels_eq rels hr p a hf)
    (plan _ _ S.part (Row.child_fixed p a hf) S.point S.transitive S.refinement) _ f

def arrow (b : Fin m) : Solver I (Answer G) :=
  match transporter R σ a b with
  | none => .done none
  | some w => enter R hg rels hr p a hf c w.rep S

variable (b : Fin m)

theorem arrow_budget (hb : 1 ≤ B) :
    Budget B s (expense n E W) f (arrow R hg rels hr p a hf c S b) := by
  unfold arrow
  split
  · exact ⟨Nat.zero_le _,fun _ hj => False.elim (List.not_mem_nil hj)⟩
  exact enter_budget R hg rels hr p a hf c _ f S hb

theorem arrow_size : Compact s ((arrow R hg rels hr p a hf c S b).run f) := by
  unfold arrow
  split
  · exact fun _ he => by contradiction
  exact enter_size R hg rels hr p a hf c _ f S

theorem arrow_exact (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (h : Valid f (arrow R hg rels hr p a hf c S b)) :
    Exact ((arrow R hg rels hr p a hf c S b).run f) (p.table (entries c) a b) := by
  revert h
  unfold arrow
  split
  · exact fun _ => (p.unreachable R a b c ‹_›).symm
  rename_i w hw
  intro h
  have ht := enter_exact R hg rels hr p a hf c w.rep f S hc hv h
  rw [Layer.moves R a b hw] at ht
  exact ht

end GI.LogSquared.Star
