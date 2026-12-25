module

public import Isomorphism.LogSquared.ModelRAM.Forms

@[expose] public section

/-! # The tag list in the precise order of the model scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {u : α → Format} {b : α → Parameter}

theorem markers (s : Space Γ u (fun i => (b i).m)) (g : Given Γ b) :
    Archive.Visible Γ (fun i => (u i).marker)
      (fun i => tags (u i).table (b i)) := by
  have two := Num.const Γ 2
  have sl := Archive.single (f := id) (x := fun _ => [false,false])
    (Word.const Γ [false,false])
  have sp := Archive.singleton_if (Word.const Γ [false,true])
    (bit_eq_num g.dim (two.mul (First.Atom.Prime.divide g.dim two)))
  have su := Archive.singleton_if (Word.const Γ [true,false])
    (bit_eq_num g.exponent ((First.Atom.Prime.divide g.exponent two).mul two))
  apply Archive.Records.congr (sl.append ((sp.append su).append s.quads))
  intro i
  simp only [tags,List.map_cons,List.map_append,apply_ite (List.map _),
    List.map_nil,Format.marker,List.singleton_append]

variable {t : α → ℕ}

theorem table_tags (h : Num Γ t) :
    Archive.Visible (Γ.bindFin (attempts t)) (fun z => (Format.ofTrial (current t z)).marker)
      (fun z => tags (Format.ofTrial (current t z)).table (current t z).val) :=
  markers (b := fun z => (current t z).val) (prepared h)
    (parse (Γ := Γ.bindFin (attempts t)) (b := fun z => (current t z).val) (trials h).entries)

end GI.LogSquared.Wide.Wire.ModelPlay
end
