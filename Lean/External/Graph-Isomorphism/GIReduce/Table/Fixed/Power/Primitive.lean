module

public import GIReduce.Table.Fixed.Power.Price
public import GIReduce.Table.Fixed.Split.Strategy

@[expose] public section

/-!
# Primitive solver with a polynomial bound on abelian factors

The nonabelian first-factor branch is forwarded unchanged. Only the
affine branch builds and traverses the rest of the fixed series. The
degree, action, and original numbered generators are passed unchanged
to both structural algorithms before any internal rescaling.
-/

namespace GI.Tables.Fixed.Power

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {s d k : ℕ}
    {R : Numbered d s G} {t : Tables.Input G} {r : Rates}
    (I : Finder d k) (A : Affine d k) (e : ℕ) (M : Merge r d) (hd : 1 ≤ d)
    (x : Residual R t k)

def Mass := ∀ y F h, (A.series y F h).sizes.prod ≤ y.N ^ (e + 1)

def affine (F : First (task x).image) (h : IsMulCommutative F.U) :
    One.Dialogue (rates r e) R t :=
  let y := task x
  let z := A.upper y.image F h
  let D := Chain.step F.factor z.1
  .charge (z.2 + y.liftUnits D * t.measure R ^ r.operation)
    ((run x.scope t e hd M (y.restore D) x.action le_rfl x.restricted).bind fun a =>
      .done (x.restore a))

def select (F : First (task x).image) : One.Dialogue (rates r e) R t :=
  letI := F.decideAbelian
  if h : IsMulCommutative F.U then affine A e M hd x F h
  else resize R r t e (here R t e) (Direct.solve M x F h)

def expand : One.Dialogue (rates r e) R t :=
  let w := I.choose (task x).image
  .charge (w.2 + Socle.setup x * t.measure R ^ r.operation) (select A e M hd x w.1)

variable (f : Replies R (rates r e) t)

theorem affine_correct (F : First (task x).image) (h : IsMulCommutative F.U)
    (hm : M.Correct) (hc : Compatible x.source (entries x.c))
    (hv : Valid f (affine A e M hd x F h)) :
    Exact ((affine A e M hd x F h).run f) x.solutions ∧
      Compact s ((affine A e M hd x F h).run f) := by
  rw [Valid,affine,Query.requests,Query.requests_bind,Query.requests,List.append_nil] at hv
  rw [affine,Query.run,Query.run_bind,Query.run]
  exact ⟨x.restore_exact hc (run_correct _ _ _ _ _ _ _ _ _ f hm (x.compatible hc) hv),
    x.restore_small (run_compact _ _ _ _ _ _ _ _ _ f)⟩

theorem expand_correct (hm : M.Correct) (hc : Compatible x.source (entries x.c))
    (hv : Orbit.Valid f (expand I A e M hd x)) :
    Exact ((expand I A e M hd x).run f) x.solutions ∧
      Compact s ((expand I A e M hd x).run f) := by
  rw [Orbit.Valid,expand,Query.requests] at hv
  rw [expand,Query.run]
  unfold select at hv ⊢
  split
  · rename_i h
    rw [dite_eq_left h] at hv
    exact affine_correct A e M hd x f _ h hm hc hv
  · rename_i h
    rw [dite_eq_right h] at hv
    rw [resize_run]
    exact Direct.solve_correct M x _ h _ hm hc (resize_valid _ _ _ _ _ _ _ hv)

def primitive : PrimitiveService (rates r e) d k where
  expand _ _ x := expand I A e M hd x

theorem primitive_correct (hm : M.Correct) : (primitive I A e M hd).Correct :=
  fun _ _ x f hv h => expand_correct I A e M hd x f hm hv.1 h

end GI.Tables.Fixed.Power
