module

public import GIMachine.Quartic.Elimination.Data
public import GIMachine.Quartic.Field.Basic
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Deterministic choice of the first nonzero pivot

The branch with no pivot needs no default row. On the other branch
the first valid index and the exact row identity are available even
when several occurrences of the pivot have identical probe values.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {cs ds : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))} {xs ys : ∀ a, List (V a)}

open First.Image

theorem by_pivot (f : ∀ a, V a →ₗ[ZMod (p a)] ZMod (p a))
    (hx : Num Γ (fun a => (xs a).length))
    (hf : Coeff (Γ.bindFin fun a => (xs a).length) (fun z => f z.1 ((xs z.1).get z.2)))
    {w : α → Bits}
    (miss : ∀ {β : Type} (e : β → α), (∀ b, pivot (xs (e b)) (f (e b)) = none) →
      Word (Γ.reindex e) (fun b => w (e b)))
    (hit : ∀ {β : Type} (e : β → α) (i : ∀ b, Fin (xs (e b)).length),
      Num (Γ.reindex e) (fun b => (i b).val) →
      (∀ b, pivot (xs (e b)) (f (e b)) = some ((xs (e b)).get (i b))) →
      Word (Γ.reindex e) (fun b => w (e b))) : Word Γ w := by
  let n := fun a => (xs a).length
  let test := fun a x => decide (f a x ≠ 0)
  have ht : Num (Γ.bindFin n) (fun z => bit (test z.1 ((xs z.1).get z.2) = true)) := by
    apply (bit_not (bit_isZero hf.num)).congr
    intro z
    simp only [test,decide_eq_true_eq,ZMod.val_eq_zero,ne_eq]
  let P := fun a => pivot (xs a) (f a) = none
  refine cases_word (P := P) (find_none (l := xs) (q := test) hx ht)
    (miss _ fun b => b.property) ?_
  let e := @Subtype.val α fun a => ¬ P a
  choose g hg using fun b : {a // ¬ P a} => Option.ne_none_iff_exists'.mp b.property
  have ht' : Num ((Γ.reindex e).bindFin fun b => n (e b))
      (fun z => bit (test (e z.1) ((xs (e z.1)).get z.2) = true)) := by
    apply ht.pull (Δ := (Γ.reindex e).bindFin fun b => n (e b)) (fun z => ⟨e z.1,z.2⟩) id
    rintro (_|_) _ <;> rfl
  obtain ⟨i,hi,eq⟩ := find_some (l := fun b => xs (e b)) (q := fun b => test (e b))
    (hx.reindex e) ht' (g := g) hg
  exact hit e i hi fun b => (hg b).trans (congrArg some (eq b).symm)

end GI.RAM.Quartic.Elimination
