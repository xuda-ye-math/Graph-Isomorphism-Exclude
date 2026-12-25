module

public import GIReduce.Table.Fixed.Represented.Table
public import GIReduce.Table.Fixed.Power.Search

@[expose] public section

/-!
# The three primitive branches

Compute one minimal normal subgroup of the faithful image. A
nonabelian one gives a single first-factor merge. An abelian one
permits a choice between a full series traversal and a clustered
action. Only the chosen branch constructs its data and makes requests.
-/

namespace GI.Tables.Fixed.Represented

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {s d k c : ℕ}
    {R : Numbered d s G} {t : Tables.Input G} {r : Rates}
    (I : Search d k) (C : Chooser d k c) (M : Merge r d) (hd : 1 ≤ d)
    (x : Residual R t k)

abbrev base (r : Rates) (k : ℕ) := Power.rates (Power.searchRates r k) (k + 3)

def affine (F : First (task x).image) (h : IsMulCommutative F.U)
    (u : Decision (task x).image c) : One.Dialogue (base r k) R t :=
  match u with
  | .serial _ => Power.affine (Power.upper I r) (k + 3) (Power.merge M k) hd x F h
  | .represented z hz => table (base r k) hd x z hz

def select (F : First (task x).image) : One.Dialogue (base r k) R t :=
  letI := F.decideAbelian
  if h : IsMulCommutative F.U then
    let w := C.choose (task x).image F h
    .charge w.2 (affine I M hd x F h w.1)
  else
    Power.resize R (Power.searchRates r k) t (k + 3) (Power.here R t _)
      (Direct.solve (Power.merge M k) x F h)

def expand : One.Dialogue (base r k) R t :=
  let w := (I.splitter r).finder.choose (task x).image
  .charge (w.2 + Socle.setup x * t.measure R ^ r.operation) (select I C M hd x w.1)

variable (f : Replies R (base r k) t)

theorem affine_correct (F : First (task x).image) (h : IsMulCommutative F.U)
    (u : Decision (task x).image c) (hm : M.Correct)
    (hc : Compatible x.source (entries x.c)) (hv : Valid f (affine I M hd x F h u)) :
    Exact ((affine I M hd x F h u).run f) x.solutions ∧
      Compact s ((affine I M hd x F h u).run f) := by
  cases u with
  | serial _ =>
    exact Power.affine_correct (Power.upper I r) (k + 3) (Power.merge M k) hd x f F h
      (Power.merge_correct M hm) hc hv
  | represented z hz => exact table_correct (base r k) hd x z hz f hc hv

theorem expand_correct (hm : M.Correct) (hc : Compatible x.source (entries x.c))
    (hv : Orbit.Valid f (expand I C M hd x)) :
    Exact ((expand I C M hd x).run f) x.solutions ∧
      Compact s ((expand I C M hd x).run f) := by
  rw [Orbit.Valid,expand,Query.requests] at hv
  rw [expand,Query.run]
  unfold select at hv ⊢
  by_cases h : IsMulCommutative ((I.splitter r).finder.choose (task x).image).1.U
  · rw [dite_eq_left h] at hv ⊢
    dsimp only at hv ⊢
    rw [Query.requests] at hv
    rw [Query.run]
    exact affine_correct I M hd x f _ h (C.choose _ _ h).1 hm hc hv
  · rw [dite_eq_right h] at hv ⊢
    rw [Power.resize_run]
    exact Direct.solve_correct _ x _ h _ (Power.merge_correct M hm) hc
      (Power.resize_valid _ _ _ _ _ _ _ hv)

def scale (r : Rates) (k c : ℕ) :=
  PrimitiveCost.power (PrimitiveCost.scale (base r k) c) 35

def prices (r : Rates) (k c : ℕ) : Prices :=
  let a := scale r k c
  ⟨PrimitiveCost.power a 45,PrimitiveCost.power a 41,PrimitiveCost.power a 26⟩

def rates (r : Rates) (k c : ℕ) : Rates :=
  {base r k with localPrice := prices r k c}

def raw : PrimitiveService (base r k) d k where
  expand _ _ x := expand I C M hd x

theorem raw_correct (hm : M.Correct) : (raw I C M hd).Correct :=
  fun _ _ x f hv h => expand_correct I C M hd x f hm hv.1 h

def reprice (a : Prices) (p : PrimitiveService r d k) :
    PrimitiveService {r with localPrice := a} d k where
  expand := @p.expand

theorem reprice_correct (a : Prices) (p : PrimitiveService r d k)
    (hp : p.Correct) : (reprice a p).Correct := hp

def primitive : PrimitiveService (rates r k c) d k :=
  reprice (prices r k c) (raw I C M hd)

theorem primitive_correct (hm : M.Correct) : (primitive I C M hd).Correct :=
  reprice_correct _ _ (raw_correct I C M hd hm)

end GI.Tables.Fixed.Represented
