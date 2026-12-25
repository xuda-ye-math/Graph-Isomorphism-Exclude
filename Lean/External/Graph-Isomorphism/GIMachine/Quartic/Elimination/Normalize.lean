module

public import GIMachine.Quartic.Elimination.Lift

@[expose] public section

/-!
# Recovering a particular solution

One final ordered search selects the first nonzero homogeneous scalar.
If it exists, divide the remaining entries by it. The missing answer
has a separate single-bit tag, including when the output width is zero.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (cs ds : List (V →ₗ[ZMod p] ZMod p)) (xs : List V)

def normalized (l : List (ZMod p × V)) :=
  (pivot l (LinearMap.fst (ZMod p) (ZMod p) V)).map fun z => z.1⁻¹ • z.2

end

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {cs ds : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))} {xs ys : ∀ a, List (V a)}

theorem normalize (hp : Num Γ p) (hc : Num Γ (fun a => (cs a).length))
    {l : ∀ a, List (ZMod (p a) × V a)}
    (h : Word Γ (fun a => rows (lifted (cs a)) (l a))) :
    Word Γ (fun a => result (cs a) (normalized (l a))) := by
  let fst := fun a => LinearMap.fst (ZMod (p a)) (ZMod (p a)) (V a)
  let j : ∀ a, Fin (lifted (cs a)).length := fun a => ⟨0, by rw [lifted_length]; omega⟩
  have len : Num Γ (fun a => (lifted (cs a)).length) :=
    (hc.add (Num.const _ 1)).congr fun _ => (lifted_length _).symm
  have col := column len h (j := j) (Num.const _ 0)
  apply by_pivot (xs := l) fst (count h) col
  · intro β e he
    apply (Word.bit _ false).congr
    intro b
    have eq := he b
    unfold fst at eq
    rw [normalized,eq]
    rfl
  · intro β e i hi he
    let z := fun b => (l (e b)).get (i b)
    have selected := row_at (Γ := Γ.reindex e) (p := fun b => p (e b))
      (V := fun b => ZMod (p (e b)) × V (e b)) (cs := fun b => lifted (cs (e b)))
      (xs := fun b => l (e b)) (i := i) (len.reindex e) (h.reindex e) hi
    obtain ⟨k,x⟩ := read_lift (Γ := Γ.reindex e) (p := fun b => p (e b))
      (V := fun b => V (e b)) (cs := fun b => cs (e b)) (z := z) (hc.reindex e) selected
    have sol := scale_row (p := fun b => p (e b)) (V := fun b => V (e b))
      (ds := fun b => cs (e b)) (x := fun b => (z b).2)
      (hp.reindex e) (k.inv (hp.reindex e)) x
    apply ((Word.bit _ true).append sol).congr
    intro b
    have eq := he b
    unfold fst at eq
    rw [normalized,eq]
    rfl

end GI.RAM.Quartic.Elimination
