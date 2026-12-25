module

public import GIReduce.Table.Fixed.Represented.Price
public import GIReduce.Table.Fixed.Represented.Choice

@[expose] public section

/-!
# A primitive residual table with a clustered representation

The new action describes the faithful image. The actual cells remain
cosets of the unquotiented stabilizer, so no information is lost in the
kernel. The final translation restores the original transport target.
-/

namespace GI.Tables.Fixed.Represented

open GI.Faithful GI.Tables.PrimitiveCost

variable {G : Type} [Group G] {s d k c : ℕ}
    {R : Numbered d s G} {t : Tables.Input G}
    (r : Rates) (hd : 1 ≤ d) (x : Residual R t k)
    (z : Label.Representation (task x).image.P) (h : z.Bounded x.degree d c)

def origin : Fin x.degree := ⟨0, x.p.positive _⟩

def table : One.Dialogue r R t :=
  (z.solve x.scope r t hd x.action (origin x) h x.restricted).bind fun a =>
    .done (x.restore a)

variable (f : Replies R r t)

theorem table_correct (hc : Compatible x.source (entries x.c))
    (hv : Valid f (table r hd x z h)) :
    Exact ((table r hd x z h).run f) x.solutions ∧
      Compact s ((table r hd x z h).run f) := by
  rw [table,valid_done] at hv
  rw [table,Query.run_bind,Query.run]
  exact ⟨x.restore_exact hc (z.solve_exact x.scope r t hd x.action (origin x) h x.restricted f
    (x.primitive.transitive _) (x.compatible hc) hv),
    x.restore_small (z.solve_compact x.scope r t hd x.action (origin x) h x.restricted f)⟩

theorem gens_length : x.scope.gens.length ≤ t.measure R ^ 3 := by
  have hm : x.m ≤ t.measure R := (x.p.parent_count.trans x.rows).trans (by have := t.header R; omega)
  have hn := le_trans (by decide : 2 ≤ 16) (t.min_measure R)
  exact (Layer.stabilizerList_length (σ := x.target) R x.a).trans
    (Size.mul (Size.one hm) (Size.mul (Size.one hn) (Size.one (t.gens_le R))))

theorem table_within (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (table r hd x z h)
      ⟨(B R t r c ^ 35) ^ 43,(B R t r c ^ 35) ^ 41,(B R t r c ^ 35) ^ 26⟩ := by
  have hk : x.degree ≤ t.measure R ^ 4 :=
    (task x).rows.trans (Nat.le_self_pow (by decide) _)
  have he := z.solve_within x.scope r t hd x.action (origin x) h hk (gens_length x)
    x.restricted f (x.restricted_small hc)
  rw [table,Query.Within,Query.localCost_bind,Query.localCost,Nat.add_zero,
    Query.requests_bind,Query.requests,List.append_nil]
  exact he

end GI.Tables.Fixed.Represented
