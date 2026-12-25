module

public import GIMachine.Quartic.Affine.Norm.Units
public import GIMachine.Quartic.Affine.Norm.Find

@[expose] public section

/-!
# Selecting the first unit root

The only use of polynomial factorization is to obtain the candidate
rows for a prime-degree binomial. The machine turns them into units
and preserves both the ordering and the fallback on a failed search.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Visible

open Module GI.FiniteAlgebra Formula Elimination First.Image
open First.Quartic.Inflation.Solvable.Multiplicative

variable {α : Type} {Γ : Context α} {p e r : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, DecidableEq (L a)] [∀ a, Finite (L a)]
    [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)} (h : Visible Γ b)
    (roots : BinomialRoots) (hr : Num Γ r) (prime : ∀ a, (r a).Prime)

include h

omit [∀ a, Finite (L a)] in
private theorem unitRows (t : ∀ a, List (L a))
    (rows : Word Γ (fun a => Elimination.rows (Coordinates.fromBasis (b a)).tests (t a))) :
    let l := fun a => (t a).map FiniteAlgebra.asUnit
    Num Γ (fun a => (l a).length) ∧
      Word (Γ.bindFin fun a => (l a).length)
        (fun z => unitWord (b z.1) ((l z.1).get z.2)) := by
  intro l
  let n := fun a => (l a).length
  have e (a : α) : n a = (t a).length := List.length_map _
  have len := count (cs := fun a => (Coordinates.fromBasis (b a)).tests) (xs := t) rows
  let i : ∀ z : Σ a, Fin (n a), Fin (t z.1).length :=
    fun z => ⟨z.2.val,z.2.isLt.trans_eq (e z.1)⟩
  have hi : Num (Γ.bindFin n) (fun z => (i z).val) := Num.finIndex Γ n
  have get := row_at (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => L z.1)
    (cs := fun z => (Coordinates.fromBasis (b z.1)).tests)
    (i := i) (xs := fun z => t z.1) (h.width.liftFin n) (rows.liftFin n) hi
  refine ⟨len.congr fun a => (e a).symm,?_⟩
  apply ((h.liftFin n).asUnit (fun z => (t z.1).get (i z)) get).congr
  intro z
  simp only [l,List.get_eq_getElem,List.getElem_map,i]

include roots hr prime

theorem candidates (x : ∀ a, (L a)ˣ) (hx : Word Γ (fun a => unitWord (b a) (x a))) :
    let l := fun a => unitCandidates (p a) (b a) (r a) (x a)
    Num Γ (fun a => (l a).length) ∧
      Word (Γ.bindFin fun a => (l a).length)
        (fun z => unitWord (b z.1) ((l z.1).get z.2)) :=
  h.unitRows _ (roots h x hr prime hx)

theorem nextUnit (x : ∀ a, (L a)ˣ) (hx : Word Γ (fun a => unitWord (b a) (x a))) :
    Word Γ (fun a => unitWord (b a) ((unitRoot (p a) (b a) (r a) (x a)).getD (x a))) := by
  let l := fun a => unitCandidates (p a) (b a) (r a) (x a)
  let n := fun a => (l a).length
  let q := fun a (y : (L a)ˣ) => decide (y ^ r a = x a)
  obtain ⟨hn,hy⟩ := h.candidates roots hr prime x hx
  let y := fun z : Σ a, Fin (n a) => (l z.1).get z.2
  have D := h.unitData.liftFin n
  have pow := D.power y hy (hr.liftFin n)
  have test := D.compare (fun z => y z ^ r z.1) (fun z => x z.1) pow (hx.liftFin n)
  exact Norm.findEncoded l q (fun a => unitWord (b a)) x hx hn hy
    (test.congr fun z => by simp only [q,y,decide_eq_true_eq])

theorem startUnit :
    Word Γ (fun a => unitWord (b a) (primeUnit (p a) (b a) (r a))) := by
  let l := fun a => unitCandidates (p a) (b a) (r a) 1
  let n := fun a => (l a).length
  let q := fun a (y : (L a)ˣ) => decide (y ^ r a = 1 ∧ y ≠ 1)
  obtain ⟨hn,hy⟩ := h.candidates roots hr prime (fun _ => 1) h.unitData.one
  let y := fun z : Σ a, Fin (n a) => (l z.1).get z.2
  have D := h.unitData.liftFin n
  have pow := D.power y hy (hr.liftFin n)
  have ok := D.compare (fun z => y z ^ r z.1) (fun _ => 1) pow D.one
  have ne := bit_not (D.compare y (fun _ => 1) hy D.one)
  exact Norm.findEncoded l q (fun a => unitWord (b a)) (fun _ => 1) h.unitData.one hn hy
    ((bit_and ok ne).congr fun z => by simp only [q,y,decide_eq_true_eq,ne_eq])

end GI.RAM.Quartic.Nonunit.Visible
