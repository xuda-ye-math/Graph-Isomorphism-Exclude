module

public import GIReduce.Bound.Intersection.Bridge
public import GIReduce.Bound.Intersection.Direct
public import GIReduce.Bound.Intersection.TwoPass

@[expose] public section

/-!
# Uniform parameters for the two structural reductions

All exponents are fixed before choosing the degree bound or the input.
The second reduction has no access to the original faithful instance.
Its two numerical promises concern the current top and the local base.
-/

namespace GI.Faithful

open GI.Bound

def layout (d : ℕ) : Layout (Input d) := ⟨⟨d⟩, fun x => x.degree⟩

structure Parameters where
  first : Prices
  second : Prices
  order : Monomial
  base : Monomial
  index : ℕ
  layers : Monomial
  mapPower : ℕ
  direct : ℕ

namespace Parameters

variable (p : Parameters)

def domains : DomainBounds :=
  ⟨p.first.bits, p.order, ⟨p.base.param + 2, p.base.size⟩⟩

def fallback := fallbackPower p.domains.candidate.param p.domains.candidate.size

def presentation (d : ℕ) : Presentations (layout d) (Internal d) :=
  ⟨p.domains, Internal.measure, fun j l => l = j.logOrder, fun x => x.measure, 5⟩

variable {d : ℕ}

abbrev First (x : Input d) := (p.presentation d).First x

abbrev Second (j : Internal d) := (p.presentation d).Second j

/-- The two local consequences of the I2 data estimates on trivial top. -/
def Allowed (j : Internal d) (r : Short d) : Prop :=
  r.J.logIndex ≤ (d + 2 + Nat.clog 2 j.measure) ^ p.index ∧
    r.B.degree + 1 ≤ (j.logOrder + 1) *
      p.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)

abbrev Request (j : Internal d) := {r : Short d // p.Allowed j r}

theorem domain_bound (j : Internal d) (r : p.Request j) :
    p.domains.Second (Scales.mk d) j.measure j.logOrder r.val.squareDegree := by
  let sc := Scales.mk d
  let L := Nat.clog 2 j.measure + 1
  have hq : 2 * r.val.q ≤ sc.P ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul sc.two_le_P
      (le_trans r.val.short (le_trans (Nat.le_add_right _ _) sc.degree_le_P))
  have he : p.domains.domain.eval sc.P L = p.base.eval sc.P L * sc.P ^ 2 := by
    simp only [domains, Monomial.eval, Nat.pow_add]
    exact Nat.mul_right_comm _ _ _
  rw [DomainBounds.Second, r.val.squareDegree_eq, he, ← Nat.mul_assoc, Nat.mul_comm (2 * _)]
  exact Nat.mul_le_mul r.property.2 hq

def child (j : Internal d) (r : p.Request j) (z : GeneratorCoset r.val.Top) : p.Second j :=
  ⟨r.val.diagonalInput r.val.computed z, fun _ hl => hl.symm ▸ p.domain_bound j r,
    r.val.diagonal_size r.val.computed z⟩

theorem child_degree (j : Internal d) (r : p.Request j) (z : GeneratorCoset r.val.Top) :
    (p.child j r z).val.degree = 2 * r.val.q * (r.val.B.degree + 1) :=
  r.val.diagonal_degree _ _

/-- The local I3 size parameter also covers the packet containing both
projections. No such parent size is included in the recursive request. -/
def size (j : Internal d) (r : p.Request j) := max j.measure r.val.measure

theorem projection_allowed (j : Internal d) (r : p.Request j) :
    SmallIndex p.index (p.size j r) r.val.topQuestion := by
  refine ⟨le_trans r.val.top_le (le_max_right _ _), le_trans r.property.1 ?_⟩
  exact Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.clog_mono_right _ (le_max_left _ _)) _) _

theorem child_bits (j : Internal d) (r : p.Request j) (z : GeneratorCoset r.val.Top) :
    (p.child j r z).val.measure ≤ (p.size j r) ^ 15 := by
  apply le_trans (r.val.diagonal_size r.val.computed z)
  rw [show 15 = 3 * 5 from rfl, Nat.pow_mul]
  exact Nat.pow_le_pow_left
    (le_trans r.val.square_le (Nat.pow_le_pow_left (le_max_right _ _) _)) _

/-- Adjust only the size exponent to cover the maximum used for I3. -/
def expanded : Prices :=
  { p.second with bits := p.second.bits.plus ⟨0, 1⟩ }

def resolution : Prices :=
  ⟨(Projection.price p.layers).plus ⟨0, 8 + p.mapPower⟩, ⟨0, 0⟩, ⟨0, 15⟩⟩

def secondPrice := p.expanded.thenRun p.resolution

def price := p.first.thenRun p.secondPrice

def directPower := Direct.exponent p.fallback p.direct

def a := max p.directPower p.price.work.param

def branch := p.price.calls.param + p.price.calls.size

def b := max p.price.work.size p.branch + 1 + 1 + 4 * (2 * p.branch)

end Parameters

end GI.Faithful
