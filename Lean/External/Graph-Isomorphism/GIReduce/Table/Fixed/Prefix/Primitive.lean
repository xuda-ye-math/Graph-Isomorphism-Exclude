module

public import GIReduce.Table.Fixed.Prefix.Traversal

@[expose] public section

/-!
# Primitive tables using the radical and simultaneous socle labels

The nonabelian case still uses one direct merge. The affine case
prepares a radical prefix and solves on the quotient by the mixed
labels. No bound on the abelian factors of the full image is used.
-/

namespace GI.Tables.Fixed.Prefix

open GI.Faithful GI.Bound

structure Factory (d k a : ℕ) where
  first : Finder d k
  build (x : ImageTask d k) (F : First x) (h : IsMulCommutative F.U) : Prepared x a

namespace Factory

variable {G : Type} [Group G] {s d k a : ℕ}
    {R : Numbered d s G} {t : Tables.Input G} {r : Rates} (I : Factory d k a)
    (hd : 5 ≤ d) (aut : Simple.ExceptionalAut d a) (M : Merge r d) (x : Residual R t k)

structure Priced (r : Rates) : Prop where
  first : I.first.Priced r
  build : ∀ y F h, (I.build y F h).price ≤ r.localPrice.work.eval (Scales.mk d).P y.N

def affine (F : First (task x).image) (h : IsMulCommutative F.U) :
    One.Dialogue (resultRates r a) R t :=
  let P := I.build (task x).image F h
  .charge (P.price + t.measure R ^ (12 + r.operation))
    ((solve hd aut M x P).bind fun y => .done (x.restore y))

def select (F : First (task x).image) : One.Dialogue (resultRates r a) R t :=
  letI := F.decideAbelian
  if h : IsMulCommutative F.U then I.affine hd aut M x F h
  else Power.resize R (rates r a) t 13 (Power.here R t 13)
    (Direct.solve (M.widen (fee r a)) x F h)

def expand : One.Dialogue (resultRates r a) R t :=
  let w := I.first.choose (task x).image
  .charge (w.2 + Socle.setup x * t.measure R ^ r.operation) (I.select hd aut M x w.1)

variable (f : Replies R (resultRates r a) t)

theorem affine_correct (F : First (task x).image) (h : IsMulCommutative F.U)
    (hm : M.Correct) (hc : Compatible x.source (entries x.c))
    (hv : Valid f (I.affine hd aut M x F h)) :
    Exact ((I.affine hd aut M x F h).run f) x.solutions ∧
      Compact s ((I.affine hd aut M x F h).run f) := by
  rw [Valid,affine,Query.requests,Query.requests_bind,Query.requests,List.append_nil] at hv
  rw [affine,Query.run,Query.run_bind,Query.run]
  exact ⟨x.restore_exact hc (solve_exact hd aut M x _ f hm hc hv),
    x.restore_small (solve_short hd aut M x _ f)⟩

theorem expand_correct (hm : M.Correct) (hc : Compatible x.source (entries x.c))
    (hv : Orbit.Valid f (I.expand hd aut M x)) :
    Exact ((I.expand hd aut M x).run f) x.solutions ∧
      Compact s ((I.expand hd aut M x).run f) := by
  rw [Orbit.Valid,expand,Query.requests] at hv
  rw [expand,Query.run]
  unfold select at hv ⊢
  split
  · rename_i h
    rw [dite_eq_left h] at hv
    exact I.affine_correct hd aut M x f _ h hm hc hv
  · rename_i h
    rw [dite_eq_right h] at hv
    rw [Power.resize_run]
    exact Direct.solve_correct (M.widen (fee r a)) x _ h _ (M.correct_widen _ hm) hc
      (Power.resize_valid _ _ _ _ _ _ _ hv)

def primitive : PrimitiveService (resultRates r a) d k where
  expand _ _ x := I.expand hd aut M x

theorem primitive_correct (hm : M.Correct) : (I.primitive hd aut M).Correct :=
  fun _ _ x f hv h => I.expand_correct hd aut M x f hm hv.1 h

end Factory
end GI.Tables.Fixed.Prefix
