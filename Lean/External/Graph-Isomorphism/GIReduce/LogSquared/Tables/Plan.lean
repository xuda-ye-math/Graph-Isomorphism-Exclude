module

public import GIReduce.LogSquared.Tables.Align
public import GIReduce.LogSquared.Tables.Refinement

@[expose] public section

/-!
# A listed transitive action inside a row group

The outer action chooses a subgroup by a point stabilizer. Its actual
action on the original rows is supplied through a listed image with
a bounded chain. Width and total index are independent parameters.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)

variable {E : ℕ} {a : Fin m}

structure Plan (μ : G →* L) (ρ : RightAction G (Fin n)) (σ : RightAction G (Fin m))
    (a : Fin m) (B E : ℕ) where
  T : Type
  group : Group T
  listing : Listing T
  image : σ.stabilizer a →* T
  row : RightAction T (Fin n)
  point : Fin n
  transitive : row.Transitive
  action : ρ.comap (σ.stabilizer a).subtype = row.comap image
  inside : μ.ker ≤ σ.stabilizer a
  fixed : (μ.comp (σ.stabilizer a).subtype).ker ≤ image.ker
  tree : Refinement row point B E

attribute [instance] Plan.group

variable (P : Plan μ ρ σ a B E)

def subrels := Service.liftList (σ.stabilizer a) rels (hr.le.trans P.inside)

theorem subrels_eq : listGroup (subrels rels hr P) = (μ.comp (σ.stabilizer a).subtype).ker := by
  rw [subrels,Service.liftList_eq,hr]
  rfl

variable (y : Cells (σ.stabilizer a) n) (f : Reply I)

def inner : Solver I (Answer (σ.stabilizer a)) :=
  solveChain (Scope.stabilizer R σ a).base (hg.pull (σ.stabilizer a).subtype) _ (subrels_eq rels hr P)
    P.listing P.image P.fixed P.row P.point P.transitive P.tree.stops P.tree.chain y

theorem inner_budget : Budget B s (E^3) f (inner R hg rels hr P y) := by
  have h := climb_budget (Scope.stabilizer R σ a).base (hg.pull (σ.stabilizer a).subtype) _ (subrels_eq rels hr P)
    (build P.listing P.image P.listing.card P.tree.chain)
    (P.fixed.trans (P.tree.last.fixes P.listing P.image))
    (leaves (toRows P.listing P.image P.row P.point P.transitive P.tree.last P.tree.stops) y) f
  exact ⟨h.1.trans (Nat.pow_le_pow_left
    ((P.tree.last.count P.listing).le.trans P.tree.leaves) 3),h.2⟩

theorem rectangle_align {T : Table G (Fin n)} (ρ : RightAction G (Fin n))
    (S : Subgroup G) (u : G) (hc : Rectangle T) :
    Rectangle (alignTable ρ T S u) := by
  intro i i' j j' x y z hx hy hz
  have he := hc hx hy hz
  change (x.val * u) * (y.val * u)⁻¹ * (z.val * u) ∈ T i (ρ.act j' u) at he
  change x.val * y.val⁻¹ * z.val * u ∈ T i (ρ.act j' u)
  simpa [mul_assoc] using he

theorem rectangle_matches {T : Table G (Fin n)} (ρ : RightAction G (Fin n))
    (hc : Rectangle T) : TernaryClosed (Matches ρ T) := by
  intro g h k hg hh hk i
  let j := ρ.act (ρ.act i g) h⁻¹
  have hm : h ∈ T j (ρ.act i g) := by simpa [j] using hh j
  rw [ρ.act_mul,ρ.act_mul]
  exact hc (hg i) hm (hk j)

theorem inner_exact (hc : Rectangle (entries y))
    (hv : Row.Rows (μ.comp (σ.stabilizer a).subtype).ker y) (hs : SmallCells s y)
    (h : Valid f (inner R hg rels hr P y)) :
    Exact ((inner R hg rels hr P y).run f)
      (Matches (ρ.comap (σ.stabilizer a).subtype) (entries y)) := by
  rw [P.action]
  exact (chain_answer (Scope.stabilizer R σ a).base (hg.pull (σ.stabilizer a).subtype) _ (subrels_eq rels hr P)
    P.listing P.image P.fixed P.row P.point P.transitive P.tree.stops P.tree.chain y f
    hc hv hs).2.2 h

theorem inner_size (hs : SmallCells s y) : Compact s ((inner R hg rels hr P y).run f) :=
  climb_size (Scope.stabilizer R σ a).base (hg.pull (σ.stabilizer a).subtype) _ (subrels_eq rels hr P)
    (build P.listing P.image P.listing.card P.tree.chain)
    (P.fixed.trans (P.tree.last.fixes P.listing P.image))
    (leaves (toRows P.listing P.image P.row P.point P.transitive P.tree.last P.tree.stops) y) f
    (fun _ _ => hs _ _)

end GI.LogSquared.Star
