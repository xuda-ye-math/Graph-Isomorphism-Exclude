module

public import GIReduce.Bound.Solvable.Affine
public import GIReduce.Bound.Solvable.Packet

@[expose] public section

/-!
# The combined work reserve for solvable-action layers

At a search probe include a derived series of degree squared.
At each comparison visit include the affine dialogue rate, even for
a visit which uses no affine call. A coordinate read costs at most
one cubic allowance each for local vector operations and membership
tests. The remaining sifts and packet operations use the same price
as for listed layers. This is a dialogue and operation ledger, not a
bit interpreter for the affine solver.
-/

namespace GI.Faithful.TopQuestion

open GI.Tables GI.Bound GI.Faithful.Layer
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d N : ℕ} (t : TopQuestion d) (h : t.measure ≤ N)

def linearSearch (N : ℕ) :=
  (t.chain N).probes * (Fixed.AtomSearch.units t.J.degree + t.J.degree^2 + 1) +
  (t.chain N).levels

include h in
theorem chain_bound : (t.chain N).levels ≤ allowance d N ∧
    (t.chain N).probes ≤ allowance d N := by
  have hd := t.degree_le
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hm := Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2
  have hu := Size.plus h₂ hm (Size.one (by omega : 1 ≤ t.measure))
  exact ⟨(t.chain N).levels_bound.trans ((Size.up h₂ hu (by decide)).trans (Layer.base t h)),
    (t.chain N).probes_bound.trans ((Size.up h₂ (Size.mul hu hm) (by decide)).trans (Layer.base t h))⟩

include h in
theorem search_bound : t.linearSearch N ≤ (allowance d N)^6 := by
  have hn := Layer.min t h
  have h₂ : 2 ≤ allowance d N := by omega
  obtain ⟨hl,hp⟩ := t.chain_bound h
  have hd := t.degree_le
  have hs := Layer.grow t h (Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2)
    (show 2 ≤ 26*1 by decide)
  exact Size.plus h₂ (Size.mul (Size.one hp) (Size.plus h₂
    (Size.plus h₂ (atom_units t h) hs) (Size.one (by omega : 1 ≤ allowance d N)))) (Size.one hl)

def perCoordinate := t.measure^3 + t.measure^3 + 1

theorem coordinate_bound (B U : Slice t.J) [B.VectorLayer U]
    (i : ℕ) (z : Additive (B.factor U)) :
    let s := B.probeSystem U
    let p := s.dialogue U.handles i z
    p.localCost s.service + (p.requests s.service).length + 1 ≤ t.perCoordinate ∧
    ∀ r ∈ p.requests s.service, ∀ g, (B.packet U r g).length ≤ t.measure^7 := by
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hd := t.degree_le
  obtain ⟨hl,hc,hb⟩ := B.probe_cost U i z h₂ (by omega)
  exact ⟨Nat.add_le_add_right (Nat.add_le_add hl hc) _,hb⟩

include h in
theorem coordinate_allowance : t.perCoordinate ≤ allowance d N := by
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  exact (Size.up h₂ (Size.plus h₂ (Size.add h₂ (le_refl (t.measure^3)) (le_refl _))
    (Size.one (by omega : 1 ≤ t.measure))) (by decide)).trans (Layer.base t h)

def perVisit := (t.affineRate+1) * t.perCoordinate

include h in
theorem visit_allowance : t.perVisit ≤ (allowance d N)^202 := by
  have hm := Layer.min t h
  have h₂ : 2 ≤ allowance d N := by omega
  exact Size.mul (Size.plus h₂ (t.affineRate_bound h) (Size.one (by omega : 1 ≤ allowance d N)))
    (Size.one (t.coordinate_allowance h))

variable {r : (t.quotientTask N).Reply} (hr : (t.quotientTask N).Exact r)

theorem profile_bound :
    ((t.back hr).audit () + (t.back hr).result.data.visits) * t.perCoordinate ≤
      (t.back hr).result.data.visits * t.perVisit := by
  rw [perVisit,← Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (t.back_billed hr) _)

def linearRounds := t.linearSearch N +
  ((t.quotientTask N).terminalVisits (N^26) + (t.back hr).result.data.visits) + 4

include h in
theorem quotient_size : (t.quotientTask N).measure ≤ N^26 :=
  (t.segment_measure _ _).trans (Nat.pow_le_pow_left h _)

include h in
theorem linear_rounds : t.linearRounds hr ≤ ((allowance d N)^2)^6 := by
  have hn := Layer.min t h
  have h₂ : 2 ≤ allowance d N := by omega
  have hl := (t.chain_bound h).1
  have ht := (t.quotientTask N).terminalVisits_bound (t.quotient_size h)
  have hv := t.back_visits hr
  rw [Nat.mul_comm 6 t.q,pow_mul] at hv
  have hu := hv.trans (Size.mul (Size.one hl) (Nat.pow_le_pow_left (stages_count t h) 6))
  rw [← pow_mul]
  exact Size.up h₂ (Size.plus h₂ (Size.plus h₂ (t.search_bound h) (Size.plus h₂ ht hu))
    (Size.one (by omega : 4 ≤ allowance d N))) (by decide)

def linearFee (e : ℕ) := SmallWork.full ((allowance d N)^2) e (t.linearRounds hr) * t.perVisit

def actionRate (e : ℕ) := e + 13

include h in
theorem linear_price (e : ℕ) :
    t.linearFee hr e ≤ (Layer.charge (actionRate e)).eval (Scales.mk d).F N := by
  have hn := Layer.min t h
  have h₀ := SmallWork.full_bound (hn.trans (Nat.le_self_pow (by decide) _))
    e (t.linear_rounds h hr)
  rw [← pow_mul] at h₀
  have he := Size.mul h₀ (t.visit_allowance h)
  refine (Size.up (by omega : 2 ≤ allowance d N) he
    (show _ ≤ 2 * SmallWork.exponent (actionRate e) by
      unfold SmallWork.exponent actionRate
      omega)).trans ?_
  rw [allowance,projectedCap,mul_pow,← pow_mul]
  exact le_rfl

end GI.Faithful.TopQuestion
