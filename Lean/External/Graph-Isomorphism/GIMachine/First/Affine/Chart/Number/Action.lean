module

public import GIMachine.First.Affine.Chart.Number.Table
public import GIMachine.First.Affine.Chart.Seed.Enumerate
public import GIMachine.First.Affine.Chart.Transport

@[expose] public section

/-!
# Action on a numbered factor from the visible seed

Once the order is readable, the regular orbit of the selected factor
provides the lifts used by the lookup. No other factors are enumerated.
-/

namespace GI.RAM.First.Affine.Chart.Number

open Formula GI.Tables.Fixed

variable {α : Type} {Γ : Context α}

theorem sectionAction {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (u : ∀ i, Joint.Section (d i) (s i) (G i)) (w : ∀ i, (u i).Seed)
    (hn : Num Γ s)
    (hb : Image.PermList Γ (fun i => (u i).factor.lower.map (u i).base.action))
    (hr : Image.PermList Γ (fun i => (w i).gens.map (u i).upperBase.action))
    (ho : Num Γ (fun i => (w i).order))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (u i).base.action (g i)))
    (hf : ∀ i, (w i).moved (g i) = (w i).T) :
    Scan.Table Γ (fun i => (w i).number.permCongr (Transport.turn (w i) (g i) (hf i)).toEquiv) :=
  table u w (fun i => Seed.sectionRoots (u i) (w i)) hn hb
    (Seed.sectionEnumerate u w hn (Seed.relations u hb) hr ho)
    (fun i => ordered_of_elements (w i) _ (Seed.sectionRoots_map (u i) (w i)))
    g hg (fun i => Transport.turn (w i) (g i) (hf i))
    (fun i => Transport.turn_val (w i) (g i) (hf i))

theorem action (z : α → Job) (h : Seeded Γ z)
    (ho : Num Γ (fun i => (z i).w.order))
    (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val))
    (hf : ∀ i, (z i).w.moved (g i) = (z i).w.T) :
    Scan.Table Γ (fun i => (z i).numbered (g i) (hf i)) :=
  sectionAction (fun i => (z i).step.context) (fun i => (z i).w)
    h.data.size h.lower (Seed.givenRoot z h) ho g hg hf

end GI.RAM.First.Affine.Chart.Number
