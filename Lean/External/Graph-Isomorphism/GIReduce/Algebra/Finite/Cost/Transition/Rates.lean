module

public import GIReduce.Algebra.Finite.Cost.Transition.Child
public import GIReduce.Algebra.Finite.Cost.Power.Effective

@[expose] public section

/-!
# Charging each restriction and the two possible endpoint shifts

The affine split needs at most one target pullback. The subspace
split can require two, first for the quotient and then for the
residual. In a coset branch we pay separately for each child.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Transition

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {c : Capacity P} {N : Frame.{u,v} p P} {h : ℕ}

def extra (b g : ℕ) := max 2 (branchCap b) * child b g

def rates (p : ℕ) [Fact p.Prime] (c : Capacity P) : Rates.{u,v} p c where
  phase := 0
  body := extra c.b c.g
  start _ := free _
  main _ _ := free _
  simple _ _ := free _
  narrow _ _ _ := free _
  affine _ _ _ := free _
  subspace _ _ _ _ := free _
  cut _ _ _ _ _ _ := ⟨_,Nat.mul_le_mul_right _ (le_max_left _ _)⟩
  gather _ _ _ hw _ _ := ⟨_,Nat.mul_le_mul_right _ (hw.trans (le_max_right _ _))⟩

theorem fits_child (s : List N.G) (f : Fits c (N.restrict s) h) :
    s.length ≤ c.g := by
  have hc := f.count
  simpa only [Frame.restrict,Transport.asMembers,List.length_map,List.length_attach] using hc

theorem fits_answer (e : Fits c N h) {a : Option (GeneratorCoset N.G)}
    (ha : SmallAnswer P a) (r : GeneratorCoset N.G) (hr : a = some r) :
    r.generators.length ≤ c.g := (ha r hr).trans e.degree

theorem cut_charge (e : Fits c N h) (i j before) (a : Option (GeneratorCoset N.G))
    (ha : SmallAnswer P a) :
    ((rates p c).cut e i j before a ha).val = 2*child c.b c.g := rfl

theorem gather_charge (e : Fits c N h) (s ws : List N.G) (hw : ws.length ≤ branchCap c.b)
    (kids : N.G → Option (GeneratorCoset (listGroup s))) (hk : ∀ w, SmallAnswer P (kids w)) :
    ((rates p c).gather e s ws hw kids hk).val = ws.length*child c.b c.g := rfl

theorem total (p : ℕ) [Fact p.Prime] (c : Capacity P) :
    (rates.{u,v} p c).total = extra c.b c.g := Nat.zero_add _

variable [DecidableEq P]

def affineUnits (x : Affine N) :=
  (affineBy (rates p _) x (starts N 0 0 (4*N.dimension+2))).charge

def rowUnits (x : Rows N) := (rowBy x (rates p _) (starts N _ _ _) (small x)).charge

theorem affineUnits_bound (x : Affine N) :
    let t := 4*N.dimension+2
    let r := reserve P N.width N.points.length N.gens.length 0 0 t
    affineUnits x ≤ (N.dimension+1)^30 * t * extra r.b r.g :=
  (affineBy (rates p _) x (starts N 0 0 _)).charge_bound.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (x.solve_work _)) (total _ _).le)

theorem rowUnits_bound (x : Rows N) :
    let t := height N.dimension
    let r := reserve P N.width N.points.length N.gens.length x.rs.length x.ts.length t
    rowUnits x ≤ leaves N.dimension * t * extra r.b r.g :=
  (rowBy x (rates p _) (starts N _ _ _) (small x)).charge_bound.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (x.solve_work _)) (total _ _).le)

end GI.FiniteAlgebra.Dispatch.Cost.Transition
