module

public import GIReduce.LogSquared.Positions.PrefixTree

@[expose] public section

/-!
# Closure for one named position inside a fixed prefix coset
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Prefix
variable {G I Q K : Type} [Group G] [Group K] [Group Q]
    (A : Named G I) (f : G →* Q)

variable (P : Check A K)

variable (hp : Law A P)

def Pack (n : ℕ) (x : A.Frame) (i : I) (g : G × K) :=
  P g x (some i) ∧ (0 < n → ∀ v, Full A P (n-1) g (push A x i v))

omit [Group K] in
theorem full_iff (n : ℕ) (x : A.Frame) (g : G × K) :
    Full A P n g x ↔ P g x none ∧ ∀ i, Pack A P n x i g := by
  cases n with
  | zero =>
    exact ⟨fun h => ⟨h none,fun i => ⟨h (some i),by omega⟩⟩,
      fun ⟨h,t⟩ i => by cases i with | none => exact h | some j => exact (t j).1⟩
  | succ n =>
    refine ⟨fun h => ⟨h.1 none,fun i => ⟨h.1 (some i),fun _ => h.2 i⟩⟩,?_⟩
    rintro ⟨h,t⟩
    exact ⟨fun i => by cases i with | none => exact h | some j => exact (t j).1,
      fun i => (t i).2 (Nat.succ_pos _)⟩

include hp in
theorem full_law (g h k : G × K) (n : ℕ) (x : A.Frame)
    (hg : Full A P n g (shifted A (k.1⁻¹*h.1) x))
    (hh : Full A P n h (shifted A (k.1⁻¹*h.1) x)) (hk : Full A P n k x) :
    Full A P n (g*h⁻¹*k) x := by
  induction n generalizing x with
  | zero => exact fun i => hp g h k x i (hg i) (hh i) (hk i)
  | succ n ih =>
    refine ⟨fun i => hp g h k x i (hg.1 i) (hh.1 i) (hk.1 i),fun i v => ?_⟩
    apply ih _ _ _ (hk.2 i v)
    · rw [push_shift]; exact hg.2 _ _
    · rw [push_shift]; exact hh.2 _ _

def part (n : ℕ) (x : A.Frame) (w : G) (i : I) : Set (G × K) :=
  {g | w⁻¹*g.1 ∈ locked A f x ∧ Pack A P n x i g}

include hp in
theorem part_closed (n : ℕ) (x : A.Frame) (w : G) (i : I) :
    TernaryClosed (part A f P n x w i) := by
  rintro g h k ⟨hg,pg⟩ ⟨hh,ph⟩ ⟨hk,pk⟩
  let L := locked A f x
  have hz : k.1⁻¹*h.1 ∈ L := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      L.mul_mem (L.inv_mem hk) hh
  have he := row_shift A x (g := k.1⁻¹*h.1) hz.1
  refine ⟨?_,hp g h k x (some i) (he.symm ▸ pg.1) (he.symm ▸ ph.1) pk.1,?_⟩
  · simpa only [Prod.fst_mul,Prod.fst_inv,mul_inv_rev,inv_inv,mul_assoc] using
      L.mul_mem hg (L.inv_mem hz)
  · intro hn v
    apply full_law A P hp g h k _ _ _ _ (pk.2 hn v)
    · rw [push_shift,he]; exact pg.2 hn _
    · rw [push_shift,he]; exact ph.2 hn _

include hp in
theorem root_closed (n : ℕ) : TernaryClosed {g | Full A P n g ([],[])} :=
  fun g h k hg hh hk => full_law A P hp g h k n ([],[]) hg hh hk

end Prefix

end Mixed
end GI.LogSquared.Positions
end

