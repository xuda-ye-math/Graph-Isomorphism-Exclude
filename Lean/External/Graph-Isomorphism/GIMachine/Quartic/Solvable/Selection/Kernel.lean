module

public import GIMachine.Quartic.Solvable.Selection.Lists
public import GIMachine.Quartic.Solvable.Multiplicative.Data

@[expose] public section

/-!
# Computing a character kernel on a variable subgroup

The scalar routine receives the generator images in the original
order. The answer is projected to the same permutation cover as
the calling stage.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

def Reads (Γ : Context α) (F : α → Frame) {H : α → Type} [∀ i, Group (H i)]
    (encode : ∀ i, H i → Bits) (χ : ∀ i, (F i).N.G →* H i) :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ z, (F (e z)).N.G, Scan.Table Δ (fun z => (F (e z)).act (g z)) →
      Word Δ (fun z => encode (e z) (χ (e z) (g z)))

variable {H : α → Type} [∀ i, CommGroup (H i)] [∀ i, DecidableEq (H i)]
    [∀ i, Finite (H i)] [∀ i, IsCyclic (H i)] {encode : ∀ i, H i → Bits}

variable (av : Multiplicative.Available) (D : Multiplicative.Data Γ H encode)
    (hn : Num Γ (fun i => (F i).n))

include av D hn

theorem kernel (hs : Gens Γ F (fun i => (F i).N.gens))
    (χ : ∀ i, (F i).N.G →* H i) (hc : Reads Γ F encode χ) :
    Gens Γ F (fun i => (F i).N.kernel (χ i)) := by
  let k := fun i => (F i).N.gens.length
  let inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have values := hc inc (fun z => (F z.1).N.gens.get z.2) (hs.entry hn)
  have w := av (fun i => (F i).view) (fun i => (F i).N.gens) H χ
    (fun _ => 1) encode D hn hs values D.one
  have out := (parts (fun i => (F i).act) (fun i => (F i).N.fiber (χ i)) hn w).1
  apply Word.congr out
  intro i
  dsimp only [Dispatch.Frame.kernel]
  cases (F i).N.fiber (χ i) <;> rfl

theorem impose {s : ∀ i, List (F i).N.G} (hs : Gens Γ F s)
    (χ : ∀ i, (F i).N.G →* H i) (hc : Reads Γ F encode χ) :
    Gens Γ F (fun i => (F i).N.impose (s i) (χ i)) := by
  let R := fun i => (F i).restrict (s i)
  let φ : ∀ i, (R i).N.G →* H i := fun i => (χ i).comp (listGroup (s i)).subtype
  have read : Reads Γ R encode φ := by
    intro β Δ e inc g hg
    exact hc inc (fun z => (g z).val) hg
  exact Gens.project (l := s) (kernel (F := R) av D hn hs.restricted φ read)

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
