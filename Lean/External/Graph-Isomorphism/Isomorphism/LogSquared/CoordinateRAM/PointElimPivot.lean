module

public import Isomorphism.LogSquared.CoordinateRAM.PointElimFrame

@[expose] public section

/-! # Locate the first nonzero extension entry using a single zero test per row -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
namespace BlockRun

variable {K V : α → Type} [∀ a, Field (K a)] [∀ a, DecidableEq (K a)]
    [∀ a, AddCommGroup (V a)] [∀ a, Module (K a) (V a)] {xs : ∀ a, List (V a)}

theorem by_pivot (f : ∀ a, V a →ₗ[K a] K a)
    (hx : Num Γ (fun a => (xs a).length))
    (hf : Num (Γ.bindFin fun a => (xs a).length) (fun z => bit (f z.1 ((xs z.1).get z.2) = 0)))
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
    apply (bit_not hf).congr
    intro z
    simp only [test,decide_eq_true_eq,ne_eq]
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

end BlockRun

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
