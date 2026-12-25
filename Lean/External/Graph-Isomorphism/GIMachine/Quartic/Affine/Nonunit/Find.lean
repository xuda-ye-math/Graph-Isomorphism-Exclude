module

public import GIMachine.Quartic.Affine.Nonunit.Basis
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# First successful row and option elimination

Searching the measured table uses the original order, including
duplicate rows. The result carries the selected row or a failure bit.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open GI.FiniteAlgebra Formula Elimination First.Image

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {cs : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))}

theorem is_zero (d : ∀ a, Coordinates (ZMod (p a)) (V a)) (x : ∀ a, V a)
    (hx : Word Γ (fun a => row (d a).tests (x a))) :
    Num Γ (fun a => bit (x a = 0)) := by
  let P := fun a (j : Fin (d a).tests.length) => (d a).tests.get j (x a) ≠ 0
  have ht := bit_not (bit_isZero (all_values hx).num)
  apply (noneFin (width hx) (p := P) (ht.congr fun z => by
    simp only [P,ZMod.val_eq_zero,ne_eq])).congr
  intro a
  congr 1
  apply propext
  constructor
  · intro h
    apply (d a).separates
    intro c hc
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact not_not.mp (h j)
  · intro h j
    simp only [P,h,map_zero,ne_eq,not_true_eq_false,not_false_eq_true]

theorem findRow (xs : ∀ a, List (V a)) (q : ∀ a, V a → Bool)
    (hc : Num Γ (fun a => (cs a).length))
    (hx : Word Γ (fun a => rows (cs a) (xs a)))
    (ht : Num (Γ.bindFin fun a => (xs a).length)
      (fun z => bit (q z.1 ((xs z.1).get z.2) = true))) :
    Word Γ (fun a => result (cs a) ((xs a).find? (q a))) := by
  let n := fun a => (xs a).length
  let P := fun a => (xs a).find? (q a) = none
  have hn := count hx
  refine cases_word (P := P) (find_none (l := xs) (q := q) hn ht) ?_ ?_
  · apply (Word.const _ [false]).congr
    intro b
    rw [show (xs b.val).find? (q b.val) = none from b.property]
    rfl
  let e := @Subtype.val α fun a => ¬ P a
  choose g hg using fun b : {a // ¬ P a} => Option.ne_none_iff_exists'.mp b.property
  have ht' : Num ((Γ.reindex e).bindFin fun b => n (e b))
      (fun z => bit (q (e z.1) ((xs (e z.1)).get z.2) = true)) := by
    apply ht.pull (Δ := (Γ.reindex e).bindFin fun b => n (e b)) (fun z => ⟨e z.1,z.2⟩) id
    rintro (_|_) _ <;> rfl
  obtain ⟨i,hi,eq⟩ := find_some (l := fun b => xs (e b)) (q := fun b => q (e b))
    (hn.reindex e) ht' (g := g) hg
  have hy := row_at (hc.reindex e) (hx.reindex e) (i := i) hi
  apply ((Word.const _ [true]).append hy).congr
  intro b
  rw [(hg b).trans (congrArg some (eq b).symm)]
  rfl

theorem by_result (z : ∀ a, Option (V a)) (hz : Word Γ (fun a => result (cs a) (z a)))
    {w : α → Bits}
    (miss : ∀ {β : Type} (e : β → α), (∀ b, z (e b) = none) →
      Word (Γ.reindex e) (fun b => w (e b)))
    (hit : ∀ {β : Type} (e : β → α) (x : ∀ b, V (e b)), (∀ b, z (e b) = some (x b)) →
      Word (Γ.reindex e) (fun b => row (cs (e b)) (x b)) →
      Word (Γ.reindex e) (fun b => w (e b))) : Word Γ w := by
  let P := fun a => z a = none
  have hn : Num Γ (fun a => bit (P a)) := by
    apply Word.congr (hz.iteTop (Num.const Γ 0).ones (Num.const Γ 1).ones)
    intro a
    dsimp only [P]
    cases z a with
    | none => rw [bit_true rfl]; rfl
    | some x => rw [bit_false (Option.some_ne_none _)]; rfl
  refine cases_word hn (miss _ fun b => b.property) ?_
  let e := @Subtype.val α fun a => ¬ P a
  choose g hg using fun b : {a // ¬ P a} => Option.ne_none_iff_exists'.mp b.property
  apply hit e g hg
  apply ((hz.reindex e).drop (Num.const _ 1)).congr
  intro b
  dsimp only [Function.comp_apply,e]
  rw [hg b]
  rfl

end GI.RAM.Quartic.Nonunit
