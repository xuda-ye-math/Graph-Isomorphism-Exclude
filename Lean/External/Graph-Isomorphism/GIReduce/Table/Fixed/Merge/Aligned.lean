module

public import GIReduce.Table.Fixed.Merge.Order

@[expose] public section

/-!
# Aligned subproblems in nested stabilizers

Translate a block pair by a known outer transporter and restrict to
the source stabilizer. The resulting square can be solved by any
compatible table algorithm. The original request base is unchanged.
-/

namespace GI.Tables.Fixed

open GI.Faithful

variable {G H J : Type} [Group G] [Group H] [Group J] {s d : ℕ} {R : Numbered d s G}

def Scope.comp (S : Scope R H) (U : Scope S.base J) : Scope R J where
  embed := S.embed.comp U.embed
  back := U.back ∘ S.back
  inverse x := by rw [Function.comp_apply, MonoidHom.comp_apply, S.inverse, U.inverse]
  gens := U.base.gens
  generated := U.base.generated

structure Aligned (H : Type) [Group H] where
  n : ℕ
  m : ℕ
  source : RightAction H (Fin n)
  target : RightAction H (Fin m)
  p : Layer source target
  a : Fin m
  u : H
  c : Cells H n

namespace Aligned

variable (x : Aligned H) (S : Scope R H)

abbrev acting := x.target.stabilizer x.a
abbrev degree := (x.p.children x.a).points.length
abbrev action := (x.p.children x.a).action

def scope : Scope S.base x.acting := Scope.stabilizer S.base x.target x.a

def nested : Scope R x.acting := S.comp (x.scope S)

def solutions := x.p.table (entries x.c) x.a (x.target.act x.a x.u)

def row (i : Fin x.degree) := (x.p.children x.a).atRow i

def adjusted (i j : Fin x.degree) : Answer H :=
  shift x.u⁻¹ (x.c (x.row i) (x.source.act (x.row j) x.u))

def restricted : Cells x.acting x.degree :=
  fun i j => (x.scope S).read (x.adjusted i j)

theorem restricted_small (h : SmallCells s x.c) : SmallCells s (x.restricted S) :=
  fun _ _ => (x.scope S).read_compact (shift_compact _ (h _ _))

theorem adjusted_iff (i j : Fin x.degree) (g : H) :
    g ∈ (GeneratorCoset.interpret (x.adjusted i j)).solutions ↔
      g * x.u ∈ entries x.c (x.row i) (x.source.act (x.row j) x.u) := by
  rw [adjusted, shift_iff, inv_inv]
  rfl

variable (hc : Compatible x.source (entries x.c))

include hc in
theorem adjusted_moves (i j : Fin x.degree) {g : H}
    (h : g ∈ (GeneratorCoset.interpret (x.adjusted i j)).solutions) :
    x.source.act (x.row i) g = x.row j := by
  apply (x.source.actEquiv x.u).injective
  rw [RightAction.actEquiv_apply, RightAction.actEquiv_apply, ← x.source.act_mul]
  exact hc.moves ((x.adjusted_iff _ _ _).mp h)

include hc in
theorem adjusted_inside (i j : Fin x.degree) :
    (GeneratorCoset.interpret (x.adjusted i j)).solutions ⊆ Set.range (x.scope S).embed := by
  intro g h
  have he := x.p.respects (x.row i) g
  rw [x.adjusted_moves hc i j h, row, row, x.p.parent_at, x.p.parent_at] at he
  exact ⟨⟨g, he.symm⟩, rfl⟩

include hc in
theorem restricted_iff (i j : Fin x.degree) (g : x.acting) :
    g ∈ entries (x.restricted S) i j ↔
      g.val * x.u ∈ entries x.c (x.row i) (x.source.act (x.row j) x.u) := by
  rw [entries, restricted, (x.scope S).read_exact (x.adjusted_inside S hc _ _), Set.mem_preimage]
  exact x.adjusted_iff _ _ _

include hc in
theorem compatible : Compatible x.action (entries (x.restricted S)) where
  moves i j g h := by
    apply (x.p.children x.a).injective
    rw [(x.p.children x.a).equivariant]
    exact x.adjusted_moves hc _ _ ((x.adjusted_iff _ _ _).mpr ((x.restricted_iff S hc _ _ _).mp h))
  ternary := by
    intro i i' j j' g h z hg hh hz
    have he := hc.ternary ((x.restricted_iff S hc _ _ _).mp hg)
      ((x.restricted_iff S hc _ _ _).mp hh) ((x.restricted_iff S hc _ _ _).mp hz)
    rw [mul_inv_rev, ← mul_assoc (g.val * x.u) x.u⁻¹, mul_inv_cancel_right, ← mul_assoc] at he
    exact (x.restricted_iff S hc _ _ _).mpr he

include hc in
theorem restricted_matches (g : x.acting) :
    g ∈ Matches x.action (entries (x.restricted S)) ↔ g.val * x.u ∈ x.solutions := by
  have ha : x.target.act x.a g.val = x.a := g.property
  rw [solutions, x.p.table_iff, x.target.act_mul, ha, and_iff_right rfl]
  have he (i : Fin x.degree) : x.row (x.action.act i g) = x.source.act (x.row i) g.val :=
    (x.p.children x.a).equivariant i g
  constructor
  · intro h y hy
    obtain ⟨i, rfl⟩ := x.p.child_index x.a hy
    have h' := (x.restricted_iff S hc _ _ _).mp (h i)
    rwa [he, ← x.source.act_mul] at h'
  · intro h i
    rw [x.restricted_iff S hc, he, ← x.source.act_mul]
    exact h _ (x.p.parent_at x.a i)

def restore (z : Answer x.acting) := shift x.u ((x.scope S).send z)

theorem restore_small {z : Answer x.acting} (h : Compact s z) : Compact s (x.restore S z) :=
  shift_compact _ ((x.scope S).send_compact h)

include hc in
theorem restore_exact {z : Answer x.acting}
    (h : Exact z (Matches x.action (entries (x.restricted S)))) : Exact (x.restore S z) x.solutions := by
  rw [Exact, restore, shift_exact, (x.scope S).send_exact, Set.image_image, show _ = _ from h]
  ext g
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (x.restricted_matches S hc y).mp hy
  intro hg
  have hm := ((x.p.table_iff _ _ _ _).mp hg).1
  let y : x.acting := ⟨g * x.u⁻¹, by
    rw [RightAction.mem_stabilizer, x.target.act_mul, hm, x.target.act_inv]⟩
  have hmul : y.val * x.u = g := inv_mul_cancel_right _ _
  exact ⟨y, (x.restricted_matches S hc y).mpr (hmul.symm ▸ hg), hmul⟩

end Aligned

end GI.Tables.Fixed
