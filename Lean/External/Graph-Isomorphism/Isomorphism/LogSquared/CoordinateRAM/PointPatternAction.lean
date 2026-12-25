module

public import Isomorphism.LogSquared.CoordinateRAM.PointAlphabet

@[expose] public section

/-! # Comparing two translates of the four ordered subsets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Source GI.RAM.First.Affine.Chart
open scoped _root_.Classical

namespace Support
variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))

def Visible (Γ : Formula.Context α) (B : ∀ i, Fin 4 → Finset (Fin (n i))) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : Fin 4) (x : ∀ z, Fin (n (e z))), Num Δ (fun z => (x z).val) →
      Num Δ (fun z => bit (x z ∈ B (e z) j))

theorem compareSets {m : ℕ} (b : Fin 4 → Finset (Fin m)) (g h : Perm m) :
    (∀ j x, bit (g x ∈ b j) = bit (h x ∈ b j)) ↔
      (Atoms.labels b).act (Atoms.base b) g = (Atoms.labels b).act (Atoms.base b) h := by
  constructor
  · intro p
    funext j
    apply Subtype.ext
    ext x
    rw [Atoms.moved,Atoms.moved,← bit_eq (g x ∈ b j),p]
    simp
  · intro p j x
    apply congrArg bit
    apply propext
    rw [← Atoms.moved,← Atoms.moved,p]

theorem translates (hn : Num Γ n) (seen : Visible Γ B) :
    Seed.Matches Γ (fun i => Atoms.labels (B i)) (fun i => Atoms.base (B i))
      (fun i => MonoidHom.id (Perm (n i))) := by
  intro β Δ e r hr g h hg hh
  let k := fun z => n (e z)
  have inc : Inclusion Γ (Δ.bindFin k) (fun z => e z.1) := ⟨some ∘ r,fun i z => hr i z.1⟩
  have v := Num.finIndex Δ k
  have a := (hg.liftFin k).apply (j := Sigma.snd) v
  have b := (hh.liftFin k).apply (j := Sigma.snd) v
  apply Num.congr (fixedFamily (fun z j => ∀ x,
    bit (g z x ∈ B (e z) j) = bit (h z x ∈ B (e z) j)) ?_)
  · intro z
    exact congrArg bit (propext (compareSets _ _ _))
  intro j
  exact bit_forall (hn.pull e r hr) (bit_eq_num
    (seen inc j (fun z => g z.1 z.2) a) (seen inc j (fun z => h z.1 z.2) b))

end Support

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
