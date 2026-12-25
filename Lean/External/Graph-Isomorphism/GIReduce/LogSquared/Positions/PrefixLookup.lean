module

public import GIReduce.LogSquared.Positions.PrefixAtom

@[expose] public section

/-!
# Looking up the unique prefix coset needed by an imposed arrow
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

open GI.Tables.Subset Coupling

variable (D : Data A K) (N : ℕ) (hd : Correct A f P D N)
    (service : ∀ p : Pair (G × K), p.Reply)

abbrev Cache (K : Type) := A.Frame → G → Result (G × K)

def Good (n : ℕ) (c : Cache A K) :=
  ∀ x, A.length x + n ≤ N → ∀ w ∈ D.reps x none, ∀ g : G × K,
    g ∈ answers (c x w) ↔ w⁻¹*g.1 ∈ locked A f x ∧ Full A P n g x

def readAt (c : Cache A K) (x : A.Frame) (u : G) :=
  ((D.reps x none).find? (fun w => D.member x (w⁻¹*u))).bind (c x)

include hd in
theorem read_iff {n : ℕ} {c : Cache A K} (hs : Good A f P D N n c)
    (x : A.Frame) (hx : A.length x + n ≤ N) (u : G) (g : G × K)
    (hu : u⁻¹*g.1 ∈ locked A f x) :
    g ∈ answers (readAt A D c x u) ↔ Full A P n g x := by
  unfold readAt
  cases he : (D.reps x none).find? (fun w => D.member x (w⁻¹*u)) with
  | none =>
    obtain ⟨w,hw,ht⟩ := hd.cover x (by omega) none u
    exact False.elim ((List.find?_eq_none.mp he w hw) ((hd.member x _).mpr ht))
  | some w =>
    have hw := List.mem_of_find?_eq_some he
    have hw' := List.find?_some he
    have ht := (hd.member x (w⁻¹*u)).mp hw'
    have hg : w⁻¹*g.1 ∈ locked A f x := by
      simpa only [mul_assoc,mul_inv_cancel_left] using (locked A f x).mul_mem ht hu
    rw [Option.bind_some,hs x hx w hw]
    exact and_iff_right hg

end Prefix

end Mixed
end GI.LogSquared.Positions
end

