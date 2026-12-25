module

public import GIReduce.Abelian.Types.Frame
public import GIReduce.Table.Entries

@[expose] public section

/-!
# One homogeneous question per ordered pair of labels

The callback returns a coset on the full stabilizer cover. Its correctness
is needed only at the actual pair of vectors. Embedding, shifting and
compression are performed independently of that correctness hypothesis.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
variable [DecidableEq P]

/-- A raw service on the computed child presentations. -/
abbrev Service := ∀ a : Labels N s, (frame N s hs hn a).V → (frame N s hs hn a).V →
  Tables.Answer (frame N s hs hn a).G

variable (A : Service N s hs hn) (x y : N.V) (a b : Labels N s)

def response : Tables.Answer (stabilizer a) :=
  A a (column a x) (wanted a (align N s hs hn a b) y)

def Correct : Prop :=
  answers (response N s hs hn A x y a b) = hits a (align N s hs hn a b) x y

theorem correct_of_joint
    (h : answers (response N s hs hn A x y a b) =
      (send a) ⁻¹' localHits a (align N s hs hn a b) x y) :
    Correct N s hs hn A x y a b :=
  h.trans (full_preimage _ _ _ _)

def shifted : Tables.Answer N.G :=
  Result.shift (stabilizer a).subtype (align N s hs hn a b) (response N s hs hn A x y a b)

theorem shifted_exact (h : Correct N s hs hn A x y a b) :
    answers (shifted N s hs hn A x y a b) = table N.action (listGroup s) x y a b := by
  unfold Correct at h
  rw [shifted,Result.shift_exact,h]
  exact hits_image x y (align_spec N s hs hn a b)

def cell : Tables.Answer N.G :=
  let t := shifted N s hs hn A x y a b
  ((Result.leaf (extra := 0) t rfl).shorten N.π N.points N.faithful N.full).answer

theorem cell_exact (h : Correct N s hs hn A x y a b) :
    answers (cell N s hs hn A x y a b) = table N.action (listGroup s) x y a b :=
  ((Result.leaf (extra := 0) (shifted N s hs hn A x y a b) rfl).shorten
    N.π N.points N.faithful N.full).correct.trans (shifted_exact N s hs hn A x y a b h)

theorem cell_short {u : GeneratorCoset N.G} (hu : cell N s hs hn A x y a b = some u) :
    u.generators.length ≤ Nat.card P * Nat.card P :=
  (Result.leaf (extra := 0) (shifted N s hs hn A x y a b) rfl).short
    N.π N.points N.faithful N.full hu

end GI.Vector.Affine.Frame.Types
