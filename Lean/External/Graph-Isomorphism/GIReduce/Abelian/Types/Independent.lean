module

public import GIReduce.Abelian.Types.Projected
public import GIReduce.Abelian.Types.Answer
public import GIReduce.Vector.Affine.Entries.Number

@[expose] public section

/-!
# An independent transport answer on a frame

Use the computed numbering on the original permutation domain and the
given faithful presentation of the available top. Both empty and nonempty
answers are recovered without enumerating either group.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
variable [DecidableEq P] (A : Service N s hs hn) (x y : N.V)

variable {Q : Type} [Group Q] (D : Projection (listGroup s) Q)

variable {m : ℕ} (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u)

def recovery : D.Recovery := D.recover N.numbered.toPerm u N.numberedDomain.faithful hu

def lookup : Labels N s → Labels N s → Tables.Answer N.G :=
  let T := matrix N s hs hn A x y
  let e := number N s hs hn
  fun a b => (T.get (e a)).get (e b)

theorem lookup_eq (a b : Labels N s) :
    lookup N s hs hn A x y a b = cell N s hs hn A x y a b := by
  change entry N s hs hn A x y (number N s hs hn a) (number N s hs hn b) = _
  rw [entry_eq,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem lookup_exact (h : ∀ a b, Correct N s hs hn A x y a b) :
    Projection.Recovery.Exact N.action (lookup N s hs hn A x y) x y := by
  intro a b
  rw [lookup_eq]
  exact cell_exact N s hs hn A x y a b (h _ _)

theorem lookup_bound (a b : Labels N s) (r : GeneratorCoset N.G)
    (hr : lookup N s hs hn A x y a b = some r) :
    r.generators.length ≤ Nat.card P * Nat.card P := by
  rw [lookup_eq] at hr
  exact cell_short N s hs hn A x y a b hr

variable (t : Tables.Answer Q)

def independent : Tables.Answer (D.enlarged N.action) := by
  let _ := labelType N s hs hn
  let _ := labelEq N s
  exact (recovery N s D u hu).answer N.action (lookup N s hs hn A x y) (roster N s hs hn) t

theorem independent_bound (n : ℕ) (ht : ∀ b, t = some b → b.generators.length ≤ n)
    (r : GeneratorCoset (D.enlarged N.action)) (hr : independent N s hs hn A x y D u hu t = some r) :
    r.generators.length ≤ n + (roster N s hs hn).length *
      (Nat.card P * Nat.card P + (m + Fintype.card P) * (Fintype.card P + m)) := by
  let _ := labelType N s hs hn
  let _ := labelEq N s
  exact (recovery N s D u hu).answer_length N.action (lookup N s hs hn A x y)
    (roster N s hs hn) t _ n (lookup_bound N s hs hn A x y) ht r hr

theorem independent_eq (h : ∀ a b, Correct N s hs hn A x y a b)
    (ht : answers t = (topInput N s hs hn A x y D h).solutions) :
    answers (independent N s hs hn A x y D u hu t) = D.seek N.action x y := by
  let _ := labelType N s hs hn
  let _ := labelEq N s
  exact (recovery N s D u hu).answer_eq N.action (lookup N s hs hn A x y) x y
    (roster N s hs hn) t (lookup_exact N s hs hn A x y h) (roster_full N s hs hn)
    (ht.trans (top_solutions N s hs hn A x y D h))

end GI.Vector.Affine.Frame.Types
