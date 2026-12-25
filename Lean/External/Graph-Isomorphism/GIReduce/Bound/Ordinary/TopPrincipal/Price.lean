module

public import GIReduce.Bound.Ordinary.TopPrincipal.Principal

@[expose] public section

/-!
# Uniform price of principal descent over a numbered top

The homogeneous price is multiplied only by the square of the root
dimension. One ordinary table price covers all the restored cells.
The independent construction and compatibility fees enter only the
local work bound.
-/

namespace GI.Faithful.Ordinary.TopPrincipal

open GI.Bound GI.Tables Elementary

def setupWork : Monomial :=
  (Perfect.raise ⟨1,13⟩ GI.Vector.Affine.Price.buildPower).plus (Perfect.raise ⟨1,13⟩ 64)

def multiplicity : Monomial := ⟨0,13*12⟩

def principalWork (r : Rates) (u : Monomial) : Monomial :=
  setupWork.plus ((multiplicity.product u).plus (Available.work r))

def principalCalls (r : Rates) (v : Monomial) : Monomial :=
  (multiplicity.product v).plus (Available.calls r)

variable {d p a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {F : Frame j} {hd : 5 ≤ d} {c : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support c r Available.extent j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (R : ℕ) (A : Leaf F c N a R) (x : N.VectorPair)

include hz in
omit [DecidableEq P] in
theorem multiplicity_bound (K : ℕ) :
    N.dimension ^ 2 ≤ multiplicity.eval K j.measure := by
  rw [multiplicity,Monomial.eval,pow_zero,one_mul,pow_mul]
  exact (Nat.pow_le_pow_left (hz.dimension.trans
    (Nat.pow_le_pow_left (j.single_size hd) 6)) 2).trans_eq (pow_mul _ 6 2).symm

include hz in
theorem setup_bound (t : GI.Vector.Affine.Frame.Tally d (Fintype.card P)
    (N.dimension * N.dimension ^ 2) (N.Chain a R)) :
    t.charge + t.result.last.gridCharge (j.single hd).measure ≤
      setupWork.eval (Scales.mk d).F j.measure := by
  rw [setupWork]
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Perfect.raise_eval,Perfect.raise_eval]
  simp only [Monomial.eval,pow_one]
  have he := Nat.mul_le_mul_left (Scales.mk d).F (j.single_size hd)
  exact Nat.add_le_add ((GI.Vector.Affine.Frame.tally_charge hz t).trans
    (Nat.pow_le_pow_left he _)) ((t.result.last.gridCharge_bound hz).trans
    (Nat.pow_le_pow_left he _))

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem principal_priced {u v : Monomial} (hp : T.Priced)
    (hA : ∀ C B y, (A C B y).localCost f ≤ u.eval (Scales.mk d).F j.measure ∧
      ((A C B y).requests f).length ≤ v.eval (Scales.mk d).P j.measure) :
    (principal hg hz ht H T h hs R A x).localCost f ≤
      (principalWork r u).eval (Scales.mk d).F j.measure ∧
    ((principal hg hz ht H T h hs R A x).requests f).length ≤
      (principalCalls r v).eval (Scales.mk d).P j.measure := by
  let t := N.chain h R hs x.positive
  let C := t.result.last
  let M := (collect A C t.result.packed x).run f
  obtain ⟨hw,hc⟩ := collect_priced A C t.result.packed x f hz hA
  obtain ⟨htw,htc⟩ := finish_priced hg hz ht H T C M f hp
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  simp only [principal,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil,List.length_append]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
    apply Nat.add_le_add (setup_bound hz R t)
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
    rw [Monomial.product_eval]
    exact Nat.add_le_add (hw.trans (Nat.mul_le_mul_right _ (multiplicity_bound hz _))) htw
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos h₂)
  rw [Monomial.product_eval]
  exact Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ (multiplicity_bound hz _))) htc

end GI.Faithful.Ordinary.TopPrincipal
