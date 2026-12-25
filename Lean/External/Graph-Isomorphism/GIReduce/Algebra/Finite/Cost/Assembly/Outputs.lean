module

public import GIReduce.Algebra.Finite.Cost.Assembly.Branch

@[expose] public section

/-!
# Sizes of uncompressed additive and multiplicative answers

The product-action stabilizer may contain more generators than the
source degree squared. Use its actual domain and base lengths. In the
full translation case also reserve one corrected element per source
generator.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Assembly

open Transport
open scoped IsMulCommutative

variable {G H P X V : Type*} [Group G] [Group H] [Fintype P] [Fintype X]
    [DecidableEq P] [DecidableEq X] [DecidableEq H]
    (π : RightAction G P) (xs : List P)
    (hf : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs)
    (σ : RightAction H X) (ys : List X)
    (hσ : Function.Injective σ.toPerm) (hy : ∀ y, y ∈ ys)

include hf hx hσ hy in
theorem pull_length (ps : List (G × H)) (y : H) :
    Sized (ps.length + (ys.length+xs.length)*(Fintype.card P+Fintype.card X))
      (pullElement π σ xs ys ps y) := by
  intro z hz
  rw [pullElement] at hz
  split at hz
  · cases hz
    exact Paired.kernelList_length π σ xs ys hx hy hf hσ ps
  · contradiction

variable {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
    (a : Coordinates (ZMod p) V) (s : List G) (f : G → V) (v : V)
    {b m : ℕ}

def pairSize (p d b m : ℕ) := m + (b*p+b)*(d+b*p)
def maxSize (p d b m : ℕ) := m + pairSize p d b m

include hf hx in
theorem additive_length (hb : xs.length ≤ b) (hm : s.length ≤ m) (ha : a.tests.length ≤ b) :
    Sized (pairSize p (Fintype.card P) b m) (additiveFiber a π xs s f v) := by
  intro z hz
  have hl := pull_length π xs hf hx (translations a.tests.length p) (additivePoints a.tests.length p)
    (translations_faithful _ _) (additivePoints_all _ _)
    (s.map fun g => (g,probe a (f g))) (probe a v) z hz
  rw [List.length_map,additivePoints_length,Fintype.card_prod,Fintype.card_fin,ZMod.card] at hl
  apply hl.trans
  unfold pairSize
  gcongr

include hf hx in
theorem full_length (ds : List G) (hd : listGroup ds = commutator G)
    (hb : xs.length ≤ b) (hm : s.length ≤ m) (ha : a.tests.length ≤ b) (hl : ds.length ≤ m) :
    Sized (maxSize p (Fintype.card P) b m) (full f s (translationFiber a π xs f ds hd) v) := by
  intro z hz
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp hz
  have h₁ : (asMembers _ ds hd).length ≤ m := by simpa [asMembers] using hl
  have h₂ : Function.Injective (π.comap (commutator G).subtype).toPerm :=
    fun _ _ he => Subtype.ext (hf he)
  have ht := additive_length _ xs h₂ hx a _ (fun g => f g.val) v hb h₁ ha r hr
  exact (corrected_length _ _ _).le.trans (Nat.add_le_add hm ht)

end GI.FiniteAlgebra.Dispatch.Cost.Assembly
