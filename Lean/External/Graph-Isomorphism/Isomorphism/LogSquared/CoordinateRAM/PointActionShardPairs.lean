module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionShardPlain

@[expose] public section

/-! # Test every ordered pair of unused letters in the section order -/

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
    (hn : Num Γ n) (seen : Visible Γ B)

def scanPairs (m : ℕ) := (List.finRange m).product (List.finRange m)
def admissible {m : ℕ} (b : Fin 4 → Finset (Fin m)) (p : Fin m × Fin m) :=
  decide (p.1 ∉ Atoms.letters b ∧ p.2 ∉ Atoms.letters b ∧ p.1 ≠ p.2)

theorem parts (w : ∀ i, Fin (n i) × Fin (n i))
    (a : Spectral.At Γ (fun i => scanPairs (n i)) w) (h : Num Γ n) :
    Num Γ (fun i => (w i).1.val) ∧ Num Γ (fun i => (w i).2.val) := by
  unfold scanPairs at a
  have k := a.parts (h.congr fun i => List.length_finRange.symm)
  have value (v : ∀ i, Fin (n i)) (q : Spectral.At Γ (fun i => List.finRange (n i)) v) :
      Num Γ (fun i => (v i).val) := by
    obtain ⟨j,hj,e⟩ := q
    apply hj.congr
    intro i
    rw [← e i,List.get_eq_getElem,List.getElem_finRange]
    rfl
  exact ⟨value _ k.1,value _ k.2⟩

include hn seen in
theorem pairBits :
    let l := fun i => (scanPairs (n i)).length
    Num (Γ.bindFin l)
      (fun z => bit (admissible (B z.1) ((scanPairs (n z.1)).get z.2) = true)) := by
  intro l
  have inc : Inclusion Γ (Γ.bindFin l) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let w := fun z : Σ i, Fin (l i) => (scanPairs (n z.1)).get z.2
  have a := parts w ⟨Sigma.snd,Num.finIndex Γ l,fun _ => rfl⟩ (hn.weaken inc)
  have p := outsideBits B seen inc (fun z => (w z).1) a.1
  have q := outsideBits B seen inc (fun z => (w z).2) a.2
  apply (bit_and p (bit_and q (bit_not (bit_eq_num a.1 a.2)))).congr
  intro z
  exact congrArg bit (propext (by simp only [admissible,decide_eq_true_eq,Fin.val_inj,w,ne_eq]))

end Support

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
