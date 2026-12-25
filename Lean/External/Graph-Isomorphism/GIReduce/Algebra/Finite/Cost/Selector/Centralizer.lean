module

public import GIReduce.Algebra.Finite.Cost.Permutation.Derived
public import GIReduce.Algebra.Finite.Cost.Permutation.Tests
public import GIReduce.Algebra.Finite.Cost.Permutation.Paired
public import GIReduce.Algebra.Finite.Cost.Bounds.Frame

@[expose] public section

/-!
# Computing the preimage of a centralizer

The membership service acts on operators by conjugation. It tests the
generator operators only. The coset enumeration runs on those explicit
tests, and the final compression runs on the faithful permutation domain.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Selector

open Module PermutationProgram Position.Batches

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] (N : Frame.{u,v} p P)

abbrev Operators := End (ZMod p) N.V

def test (s : List N.G) (g : N.G) : Plan N.G (Operators N) Bool :=
  every (fun x => sends (N.action.act x) (N.action.act x) g) s

theorem fixed_iff (x g : N.G) :
    N.action.onEnd.vectors.act (N.action.act x) g = N.action.act x ↔
    N.action.act g * N.action.act x = N.action.act x * N.action.act g := by
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    have he := LinearMap.congr_fun h (N.action.act g v)
    change N.action.act g (N.action.act x (N.action.act g⁻¹ (N.action.act g v))) = _ at he
    rw [show N.action.act g⁻¹ (N.action.act g v) = v from N.action.vectors.act_inv v g] at he
    exact he
  · intro h
    apply LinearMap.ext
    intro v
    change (N.action.act g * N.action.act x) (N.action.act g⁻¹ v) = _
    rw [h,mul_apply_eq_comp,show N.action.act g (N.action.act g⁻¹ v) = v from
      N.action.vectors.inv_act v g]

theorem test_spec (s : List N.G) {k : ℕ} (hk : s.length ≤ k) (g : N.G) :
    let _ := N.coords.endomorphisms.decEq
    Computes N.action.onEnd.vectors (test N s g) (N.centralTest s g) (k*2) := by
  intro inst
  unfold test Frame.centralTest
  refine (every_spec s ?_).relax (Nat.mul_le_mul_right _ hk)
  intro x _
  exact (sends_spec _ _ _ _).replace (by simp only [fixed_iff])

def central (s : List N.G) :=
  (Duplex.left (small (test N s) N.gens (N.dimension^29))).bind fun l =>
    Duplex.right (compress N.points l)

def centralUnits (d b g k : ℕ) :=
  smallUnits g (b^29) (k*2) + (b^29*(2*g))*compressionRate d b

variable [DecidableEq P]

def centralService :=
  let _ := N.coords.endomorphisms.decEq
  Duplex.service (service N.action.onEnd.vectors) (service N.π)

variable {N} {c : Capacity P} {h : ℕ}

theorem central_spec (e : Fits c N h) (s : List N.G) {k : ℕ} (hk : s.length ≤ k)
    (hi : (N.central (listGroup s)).index ≤ N.dimension^29) :
    Duplex.Uses (centralService N) (central N s) (N.centralList s)
      (centralUnits (Fintype.card P) c.b c.g k) := by
  let _ := N.coords.endomorphisms.decEq
  have hc := Nat.pow_le_pow_left (N.dimension_width.trans e.width) 29
  have ht := small_spec (test N s) N.action.onEnd.vectors _ _ (N.centralTest_iff s)
    (test_spec N s hk) N.gens e.count _ hc N.generated hi
  refine (ht.uses.left _).bind ?_
  have hl := (smallGenerators_spec _ _ (N.centralTest_iff s) N.gens _ N.generated hi).2
  have hb := hl.trans (Nat.mul_le_mul hc (Nat.mul_le_mul_left 2 e.count))
  exact ((compress_spec N.π N.faithful N.points N.full e.points _).uses.right _).relax
    (Nat.mul_le_mul_right _ hb)

end GI.FiniteAlgebra.Dispatch.Cost.Selector
