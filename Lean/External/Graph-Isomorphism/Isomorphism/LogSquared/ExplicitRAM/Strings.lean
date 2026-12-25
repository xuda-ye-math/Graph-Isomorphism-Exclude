module

public import Isomorphism.LogSquared.ExplicitRAM.Transport

@[expose] public section

/-!
# Compiling the string tag into the common matrix format
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}

open GI.Vector.Homogeneous.Terminal
variable {ρ : ∀ i, RightAction (c i).denote (Fin (n i))}
    {a b : ∀ i, Fin (n i) → Bits}

theorem Given.strings {d : α → ℕ} (h : Given Γ c)
    (hw : Word Γ (fun i => body (c i) (.strings (n i) (ρ i) (a i) (b i)))) :
    Word Γ (fun i => packet (d i) (c i) (.strings (n i) (ρ i) (a i) (b i))) := by
  let g := fun i => (c i).generators.map (fun x => (ρ i).toPerm ((c i).project x))
  let code := fun (z : ∀ i, Fin (n i) → Bits) i => (colors (n i)).put (z i)
  have hw' : Word Γ (fun i => Codec.nat.put (n i) ++
      ((Codec.permutation (n i)).list.put (g i) ++ (code a i ++ code b i))) := by
    apply (hw.drop (Num.const _ 2)).congr
    intro i
    simp only [body,List.append_assoc]
    rfl
  obtain ⟨hn,hs⟩ := readNat hw'
  obtain ⟨hg,ht⟩ := readList hs
  obtain ⟨ha,hb⟩ := Cursor.cut (x := a) (tail := code b) (fun i => colors_ok (n i)) ht
  have cols := h.paired (ρ := ρ) hn hg
  let u := fun i => cell (c i) (ρ i) (a i) (b i)
  have law (i : α) : Compatible (ρ i) (fun r s => projected (c i) (u i r s)) := by
    unfold u
    rw [cell_exact]
    exact stringTable_compatible _ _ _
  exact h.assemble (d := d) (ρ := ρ) (u := u) (law := law) hn cols
    (Wire.strings (a := a) (b := b) h.degree hn cols ha hb)

end GI.LogSquared.Explicit.Wire
end
