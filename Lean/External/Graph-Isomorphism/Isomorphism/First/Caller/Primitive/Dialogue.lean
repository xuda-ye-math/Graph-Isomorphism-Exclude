module

public import GIReduce.Table.Fixed.Prefix.Primitive

@[expose] public section

/-!
# The actual primitive dialogue before restoring the alignment

Both branches return an answer in the stabilizer. The nonabelian
branch contains exactly the explicit recompression of the one-block
result. The affine branch retains its charge for preparing the radical
prefix. Reattaching the transporter changes neither cost nor log.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive

open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Prefix GI.Faithful

variable {G : Type} [Group G] {d p k a : ℕ} {r : Rates}
    {R : Numbered d p G} {t : Tables.Input G}
    (I : Factory d k a) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut d a) (M : Merge r d)
    (x : Tables.Residual R t k) (F : First (task x).image)

def affine (ha : IsMulCommutative F.U) : Cmd R (resultRates r a) t (Answer x.acting) :=
  let P := I.build (task x).image F ha
  .charge (P.price + t.measure R ^ (12+r.operation)) (solve hd aut M x P)

def direct (a : ℕ) (ha : ¬ IsMulCommutative F.U) :
    Cmd R (resultRates r a) t (Answer x.acting) :=
  Power.resize R (Prefix.rates r a) t 13 (Power.here R t 13)
    ((Direct.one (M.widen (fee r a)) x F ha).bind fun z => .done (shrink x.scope.base z))

def choose : Cmd R (resultRates r a) t (Answer x.acting) :=
  letI := F.decideAbelian
  if ha : IsMulCommutative F.U then affine I hd aut M x F ha
  else direct M x F a ha

variable (f : Replies R (resultRates r a) t)

theorem choose_compact : Compact p ((choose I hd aut M x F).run f) := by
  unfold choose
  split
  · exact solve_short hd aut M x _ f
  · erw [direct,Power.resize_run,Query.run_bind,Query.run]
    exact shrink_compact _ _

theorem choose_run :
    x.restore ((choose I hd aut M x F).run f) = (I.select hd aut M x F).run f := by
  let _ := F.decideAbelian
  by_cases ha : IsMulCommutative F.U
  · simp only [choose,Factory.select,ha,dite_true,affine,Factory.affine,
      Query.run,Query.run_bind]
  · erw [choose,dite_eq_right ha,Factory.select,dite_eq_right ha,direct,Fixed.Direct.solve,
      Power.resize_run,Power.resize_run,Query.run_bind,Query.run_bind]
    rfl

theorem choose_requests :
    (choose I hd aut M x F).requests f = (I.select hd aut M x F).requests f := by
  let _ := F.decideAbelian
  by_cases ha : IsMulCommutative F.U
  · simp only [choose,Factory.select,ha,dite_true,affine,Factory.affine,
      Query.requests,Query.requests_bind,List.append_nil]
  · erw [choose,dite_eq_right ha,Factory.select,dite_eq_right ha,direct,Fixed.Direct.solve,
      Power.resize_requests,Power.resize_requests,Query.requests_bind,Query.requests_bind]
    rfl

theorem choose_cost :
    (choose I hd aut M x F).localCost f = (I.select hd aut M x F).localCost f := by
  let _ := F.decideAbelian
  by_cases ha : IsMulCommutative F.U
  · simp only [choose,Factory.select,ha,dite_true,affine,Factory.affine,
      Query.localCost,Query.localCost_bind,Nat.add_zero]
  · erw [choose,dite_eq_right ha,Factory.select,dite_eq_right ha,direct,Fixed.Direct.solve,
      Power.resize_cost,Power.resize_cost,Query.localCost_bind,Query.localCost_bind]
    rfl

end GI.Graph.FirstPlans.Frame.Layers.Primitive
