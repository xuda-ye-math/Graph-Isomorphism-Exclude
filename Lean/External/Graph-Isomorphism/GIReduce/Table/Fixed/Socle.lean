module

public import GIReduce.Table.Fixed.Direct

@[expose] public section

/-!
# A minimal normal subgroup suffices outside the affine case

Choose one minimal normal subgroup of the faithful image. Its generators
determine whether it is abelian. Only that branch requests a chain above
the chosen subgroup. Both group operations are independent of the cells.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.Bound

structure Finder (d k : ℕ) where
  choose (x : ImageTask d k) : First x × ℕ

structure Affine (d k : ℕ) where
  upper (x : ImageTask d k) (F : First x) (h : IsMulCommutative F.U) :
    Chain x.P x.b F.U × ℕ

variable {d k : ℕ} (I : Finder d k) (A : Affine d k)

def Finder.Priced (r : Rates) :=
  ∀ x, (I.choose x).2 ≤ r.localPrice.work.eval (Scales.mk d).P x.N

def Affine.Priced (r : Rates) :=
  ∀ x F h, (A.upper x F h).2 ≤ r.localPrice.work.eval (Scales.mk d).P x.N

def Affine.series (x : ImageTask d k) (F : First x) (h : IsMulCommutative F.U) : Chain x.P x.b ⊥ :=
  .step F.factor (A.upper x F h).1

def Affine.AbelianBound :=
  ∀ x F h, (A.series x F h).sizes.prod ≤ x.N ^ 4

def Affine.MultiplicityBound :=
  ∀ x F h, (A.series x F h).narrow x.N

namespace Socle

variable {G : Type} [Group G] {s : ℕ}
    {R : Numbered d s G} {t : Tables.Input G} {r : Rates}
    (M : Merge r d) (hd : 1 ≤ d) (x : Residual R t k)

def setup := extraUnits x + t.measure R ^ 11

def affine (F : First (task x).image) (h : IsMulCommutative F.U) : One.Dialogue r R t :=
  let y := task x
  let z := A.upper y.image F h
  let D := Chain.step F.factor z.1
  .charge (z.2 + y.liftUnits D * t.measure R ^ r.operation)
    (((y.restore D).run x.scope t hd M x.action le_rfl x.restricted).bind fun a =>
      .done (x.restore a))

def select (F : First (task x).image) : One.Dialogue r R t :=
  letI := F.decideAbelian
  if h : IsMulCommutative F.U then affine A M hd x F h
  else Direct.solve M x F h

def expand : One.Dialogue r R t :=
  let w := I.choose (task x).image
  .charge (w.2 + setup x * t.measure R ^ r.operation) (select A M hd x w.1)

variable (f : Replies R r t)

theorem affine_correct (F : First (task x).image) (h : IsMulCommutative F.U)
    (hm : M.Correct) (hc : Compatible x.source (entries x.c))
    (hv : Valid f (affine A M hd x F h)) :
    Exact ((affine A M hd x F h).run f) x.solutions ∧ Compact s ((affine A M hd x F h).run f) := by
  let y := task x
  let D := y.restore (A.series y.image F h)
  rw [Valid, affine, Query.requests, Query.requests_bind, Query.requests, List.append_nil] at hv
  rw [affine, Query.run, Query.run_bind, Query.run]
  exact ⟨x.restore_exact hc (D.sound x.scope t hd M f hm x.action le_rfl x.restricted
      (x.compatible hc) hv),
    x.restore_small (D.compressed x.scope t hd M f x.action le_rfl x.restricted)⟩

theorem expand_correct (hm : M.Correct) (hc : Compatible x.source (entries x.c))
    (hv : Orbit.Valid f (expand I A M hd x)) :
    Exact ((expand I A M hd x).run f) x.solutions ∧ Compact s ((expand I A M hd x).run f) := by
  rw [Orbit.Valid, expand, Query.requests] at hv
  rw [expand, Query.run]
  unfold select at hv ⊢
  split
  · rename_i h
    rw [dite_eq_left h] at hv
    exact affine_correct A M hd x f _ h hm hc hv
  · rename_i h
    rw [dite_eq_right h] at hv
    exact Direct.solve_correct M x _ h f hm hc hv

def primitive : PrimitiveService (Fixed.rates r) d k where
  expand _ _ x := expand (r := r) I A M hd x

theorem primitive_correct (hm : M.Correct) : (primitive I A M hd).Correct :=
  fun _ _ x f hv h => expand_correct I A M hd x f hm hv.1 h

end Socle

end GI.Tables.Fixed
