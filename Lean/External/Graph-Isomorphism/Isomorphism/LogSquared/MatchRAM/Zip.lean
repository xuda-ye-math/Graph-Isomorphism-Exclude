module

public import Isomorphism.LogSquared.MatchRAM.Project

@[expose] public section

/-! # Pairing the common prefix of two independently chosen lists -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a b : α → Deck} {x y : ∀ i, (a i).G} {l : ∀ i, List (a i).G}

variable {t : ∀ i, List (b i).G}

theorem Items.get (h : Items Γ a l) (w : Ready Γ a) (j : ∀ i, Fin (l i).length)
    (r : Num Γ (fun i => (j i).val)) : Mark Γ a (fun i => (l i).get (j i)) :=
  Atom.Probe.get (l := l) (f := fun i => ⇑(a i).act) h w.size (i := j) r

theorem zipped (w : Ready Γ a) (v : Ready Γ b) (h : Items Γ a l) (g : Items Γ b t) :
    Items Γ (fun i => pair (a i) (b i)) (fun i => (l i).zip (t i)) := by
  let u := fun i => (l i).zip (t i)
  let n := fun i => (u i).length
  have k : Num Γ n := (h.count.iteLe g.count h.count g.count).congr fun i => by
    simp only [n,u,List.length_zip,min_def]
  have lt (z : Σ i, Fin (n i)) :
      z.2.val < (l z.1).length ∧ z.2.val < (t z.1).length := by
    simpa only [n,u,List.length_zip,lt_min_iff] using z.2.isLt
  have r := Num.finIndex Γ n
  have b₁ := (h.lift n).get (w.lift n) (fun z => ⟨z.2.val,(lt z).1⟩) r
  have b₂ := (g.lift n).get (v.lift n) (fun z => ⟨z.2.val,(lt z).2⟩) r
  have a₁ := pair_mark (w.lift n) (v.lift n)
    (p := fun z => ((l z.1).get ⟨z.2.val,(lt z).1⟩,(t z.1).get ⟨z.2.val,(lt z).2⟩)) b₁ b₂
  apply items
  apply Archive.visible k
  apply Word.congr a₁
  intro z
  simp only [u,List.get_eq_getElem,List.getElem_zip]
  rfl

end GI.LogSquared.Wide.Wire.MatchPlay
end
