module

public import GIReduce.Table.Fixed.Price

@[expose] public section

/-!
# Feeding an aligned primitive block to the fixed-series solver

Postmultiply every transported cell by the inverse alignment. The moves
law forces every resulting element into the stabilizer. Reading its
generators there is exact. Restoring the alignment on the whole answer
returns the original ambient pair entry.
-/

namespace GI.Tables.Residual

open GI.Faithful GI.Tables.Fixed

variable {G : Type} [Group G] {s d k : ℕ} {R : Numbered d s G}
    {t : Tables.Input G} (x : Residual R t k)

abbrev acting := x.target.stabilizer x.a
abbrev degree := (x.p.children x.a).points.length
abbrev action := (x.p.children x.a).action

def scope : Scope R x.acting := Scope.stabilizer R x.target x.a

def row (i : Fin x.degree) := (x.p.children x.a).atRow i

def adjusted (i j : Fin x.degree) : Answer G :=
  shift x.u⁻¹ (x.c (x.row i) (x.source.act (x.row j) x.u))

def restricted : Cells x.acting x.degree :=
  fun i j => x.scope.read (x.adjusted i j)

theorem restricted_small (h : SmallCells s x.c) : SmallCells s x.restricted :=
  fun _ _ => x.scope.read_compact (shift_compact _ (h _ _))

theorem adjusted_iff (i j : Fin x.degree) (g : G) :
    g ∈ (GeneratorCoset.interpret (x.adjusted i j)).solutions ↔
      g * x.u ∈ entries x.c (x.row i) (x.source.act (x.row j) x.u) := by
  rw [adjusted, shift_iff, inv_inv]
  rfl

variable (hc : Compatible x.source (entries x.c))

include hc in
theorem adjusted_moves (i j : Fin x.degree) {g : G}
    (h : g ∈ (GeneratorCoset.interpret (x.adjusted i j)).solutions) :
    x.source.act (x.row i) g = x.row j := by
  apply (x.source.actEquiv x.u).injective
  rw [RightAction.actEquiv_apply, RightAction.actEquiv_apply, ← x.source.act_mul]
  exact hc.moves ((x.adjusted_iff _ _ _).mp h)

include hc in
theorem adjusted_inside (i j : Fin x.degree) :
    (GeneratorCoset.interpret (x.adjusted i j)).solutions ⊆ Set.range x.scope.embed := by
  intro g h
  have he := x.p.respects (x.row i) g
  rw [x.adjusted_moves hc i j h, row, row, x.p.parent_at, x.p.parent_at] at he
  exact ⟨⟨g, he.symm⟩, rfl⟩

include hc in
theorem restricted_iff (i j : Fin x.degree) (g : x.acting) :
    g ∈ entries x.restricted i j ↔
      g.val * x.u ∈ entries x.c (x.row i) (x.source.act (x.row j) x.u) := by
  rw [entries, restricted, x.scope.read_exact (x.adjusted_inside hc _ _), Set.mem_preimage]
  exact x.adjusted_iff _ _ _

include hc in
theorem compatible : Compatible x.action (entries x.restricted) where
  moves i j g h := by
    apply (x.p.children x.a).injective
    rw [(x.p.children x.a).equivariant]
    exact x.adjusted_moves hc _ _ ((x.adjusted_iff _ _ _).mpr ((x.restricted_iff hc _ _ _).mp h))
  ternary := by
    intro i i' j j' g h z hg hh hz
    have he := hc.ternary ((x.restricted_iff hc _ _ _).mp hg)
      ((x.restricted_iff hc _ _ _).mp hh) ((x.restricted_iff hc _ _ _).mp hz)
    rw [mul_inv_rev, ← mul_assoc (g.val * x.u) x.u⁻¹, mul_inv_cancel_right, ← mul_assoc] at he
    exact (x.restricted_iff hc _ _ _).mpr he

include hc in
theorem restricted_matches (g : x.acting) :
    g ∈ Matches x.action (entries x.restricted) ↔ g.val * x.u ∈ x.solutions := by
  have ha : x.target.act x.a g.val = x.a := g.property
  rw [solutions, x.p.table_iff, x.target.act_mul, ha, and_iff_right rfl]
  have he (i : Fin x.degree) : x.row (x.action.act i g) = x.source.act (x.row i) g.val :=
    (x.p.children x.a).equivariant i g
  constructor
  · intro h y hy
    obtain ⟨i, rfl⟩ := x.p.child_index x.a hy
    have h' := (x.restricted_iff hc _ _ _).mp (h i)
    rwa [he, ← x.source.act_mul] at h'
  · intro h i
    rw [x.restricted_iff hc, he, ← x.source.act_mul]
    exact h _ (x.p.parent_at x.a i)

def restore (z : Answer x.acting) := shift x.u (x.scope.send z)

theorem restore_small {z : Answer x.acting} (h : Compact s z) : Compact s (x.restore z) :=
  shift_compact _ (x.scope.send_compact h)

include hc in
theorem restore_exact {z : Answer x.acting}
    (h : Exact z (Matches x.action (entries x.restricted))) : Exact (x.restore z) x.solutions := by
  rw [Exact, restore, shift_exact, x.scope.send_exact, Set.image_image, show _ = _ from h]
  ext g
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (x.restricted_matches hc y).mp hy
  intro hg
  have hm := ((x.p.table_iff _ _ _ _).mp hg).1
  let y : x.acting := ⟨g * x.u⁻¹, by
    rw [RightAction.mem_stabilizer, x.target.act_mul, hm, x.target.act_inv]⟩
  have hmul : y.val * x.u = g := inv_mul_cancel_right _ _
  exact ⟨y, (x.restricted_matches hc y).mpr (hmul.symm ▸ hg), hmul⟩

end GI.Tables.Residual
