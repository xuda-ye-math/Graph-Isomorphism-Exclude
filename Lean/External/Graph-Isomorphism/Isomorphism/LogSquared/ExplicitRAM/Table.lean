module

public import Isomorphism.LogSquared.ExplicitRAM.Matrix

@[expose] public section

/-!
# Writing the numbered matcher packet

The query keeps its original parameter in the enclosing controller.
The packet itself contains the cover degree and row count.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}

open GI.Vector.Homogeneous.Terminal

def packet {m : ℕ} (t : ℕ) (c : Cover (Fin m)) (q : Request c) :=
  ((prepare q).item.packet (presentation t c)).encode

variable {d : α → ℕ} {ρ : ∀ i, RightAction (c i).denote (Fin (n i))}
    {u : ∀ i, Fin (n i) → Fin (n i) → Reply (c i)}
    {law : ∀ i, Compatible (ρ i) (fun r s => projected (c i) (u i r s))}

theorem Given.assemble (h : Given Γ c) (hn : Num Γ n)
    (hg : Scan.Batch Γ (fun i => Wire.paired (c i) (ρ i))) (hu : Cells Γ c u) :
    Word Γ (fun i => ((lifted (ρ i) (u i) (law i)).packet (presentation (d i) (c i))).encode) := by
  have hc : Cells Γ c (fun i r s => close (c i) (u i r s)) := hu.closeAll h
  exact h.degree.put.append (hn.put.append (Word.append hg (hc.write hn)))

theorem Given.table (h : Given Γ c)
    (hw : Word Γ (fun i => body (c i) (.table (n i) (ρ i) (u i) (law i)))) :
    Word Γ (fun i => packet (d i) (c i) (.table (n i) (ρ i) (u i) (law i))) := by
  let g := fun i => (c i).generators.map (fun x => (ρ i).toPerm ((c i).project x))
  let matrix := fun i => (Tables.Packet.matrixCodec (v i) (n i)).put
    (fun r s => ambient (c i) (u i r s))
  have hw' : Word Γ (fun i => Codec.nat.put (n i) ++
      ((Codec.permutation (n i)).list.put (g i) ++ matrix i)) := by
    apply (hw.drop (Num.const _ 2)).congr
    intro i
    simp only [body,List.append_assoc]
    rfl
  obtain ⟨hn,hs⟩ := readNat hw'
  obtain ⟨hg,hm⟩ := readList hs
  exact h.assemble (d := d) (ρ := ρ) (u := u) (law := law) hn
    (h.paired (ρ := ρ) hn hg) (Cells.read h.degree hn hm)

end GI.LogSquared.Explicit.Wire
end
