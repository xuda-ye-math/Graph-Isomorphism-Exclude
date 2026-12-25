module

public import Isomorphism.LogSquared.CircuitRAM.Memory

@[expose] public section

/-! # A uniform charged pass over a straight-line program -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Atom
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
namespace Evaluate

variable {α : Type} {Γ : Context α}
    {H : α → Type} [∀ a, Group (H a)] {c : ∀ a, H a → Bits}
    {p : α → List Instruction} {s : ∀ a, List (H a)}

abbrev store (c : ∀ a, H a → Bits) (x : ∀ a, List (H a)) :=
  fun a => GI.RAM.Quartic.Aligned.Common.fields ((x a).map (c a))

theorem get {i : α → ℕ} (w : Word Γ (store c s))
    (hi : Num Γ i) (h : ∀ a, i a < (s a).length) :
    Word Γ (fun a => c a ((s a).getD (i a) 1)) := by
  apply (Fields.indexed (l := fun a => (s a).map (c a)) w hi
    (fun a => by simpa using h a)).congr
  intro a
  simp [List.getD,h a]

variable (D : Data Γ H c) (inv : Inversion Γ H c)
    (legal : ∀ a, LegalProgram (s a).length (p a))
    (hp : Word Γ (fun a => formatGate.list.put (p a)))

include D inv legal hp

theorem step :
    let w := fun a i => memory (c a) (s a) (p a) i
    Word ((Γ.bindFin fun a => (p a).length).adjoin (fun z => w z.1 z.2.val))
      (fun z => w z.1 (z.2.val+1)) := by
  let n := fun a => (p a).length
  let r := fun z : Σ a, Fin (n a) => registers (s z.1) (p z.1) z.2.val
  let op := fun z : Σ a, Fin (n a) => (p z.1).get z.2
  let Δ := (Γ.bindFin n).adjoin (store (fun z => c z.1) r)
  let inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have src : Word Δ (store (fun z => c z.1) r) := Word.input Δ none
  have idx : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
  obtain ⟨a,b,d⟩ := addresses (p := fun z : Σ i, Fin (n i) => p z.1) (hp.weaken inc) Sigma.snd idx
  have safe : ∀ z, Legal (r z).length (op z) := by
    intro z
    unfold r
    rw [size _ _ _ z.2.isLt.le]
    exact legal z.1 z.2
  have x := get (s := r) (c := fun z => c z.1) src a (fun z => (safe z).1)
  have y := get (s := r) (c := fun z => c z.1) src b (fun z => (safe z).2.1)
  have u := get (s := r) (c := fun z => c z.1) src d (fun z => (safe z).2.2)
  have z := D.mul inc _ _ (D.mul inc _ _ x y) (inv inc _ u)
  exact (src.append (Fields.frame_word z)).congr fun w =>
    (next (c w.1) (s w.1) (p w.1) w.2).symm

end Evaluate

end GI.LogSquared.StraightLine
end
