module

public import GIMachine.First.Atom.Lift.Result
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Membership

@[expose] public section

/-!
# Applying an automorphism to the complete alphabet

A first transfer evaluates the quotient on the conjugated lifts. A
second transfer uses the two aligned lists in the simple quotient to
transport its whole roster. Membership in each old and new letter
then identifies the image of every entry of the alphabet.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Rows.RowMarks

variable {α : Type} {Γ : Formula.Context α}

theorem transfer {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] {m n : α → ℕ}
    (f : ∀ i, G i →* Perm (m i)) (v : ∀ i, H i →* Perm (n i)) (π : ∀ i, G i →* H i)
    (hf : ∀ i, Function.Injective (f i))
    (l : ∀ i, List (G i)) (hl : ∀ i, listGroup (l i) = ⊤)
    (e : ∀ i, H i ≃* H i) (c : ∀ i, G i → G i)
    (hc : ∀ i g, π i (c i g) = e i (π i g))
    (hm : Num Γ m) (hn : Num Γ n)
    (hs : PermList Γ (fun i => (l i).map (f i)))
    (ht : PermList Γ (fun i => ((l i).map (π i)).map (v i)))
    (hu : PermList Γ (fun i => ((l i).map (c i)).map (f i))) :
    PermList Γ (fun i => ((l i).map (π i)).map (fun y => v i (e i y))) := by
  have hπ : PermList Γ (fun i => (l i).map ((v i).comp (π i))) := by
    apply Word.congr ht
    intro i
    simp only [List.map_map]
    rfl
  apply Word.congr (Atom.Lift.transfer f (fun i => (v i).comp (π i)) hf l
    (fun i => (l i).map (c i)) hl hm hn hs hπ hu)
  intro i
  simp only [List.map_map,Function.comp_def,MonoidHom.comp_apply,hc]

theorem alphabetAction {x : α → Catalogue} (r : Catalogue.Data Γ x)
    (e : ∀ i, MulAut (x i).v.G)
    (he : PermList Γ (fun i => (x i).s.map (fun t => (x i).v.act (e i t)))) :
    Scan.Table Γ (fun i => (x i).alpha.perm (e i)) := by
  have hr := Atom.Lift.transfer (G := fun i => (x i).v.G)
    (fun i => (x i).v.act) (fun i => (x i).v.act.comp (e i).toMonoidHom)
    (fun i => (x i).v.faithful) (fun i => (x i).s) (fun i => (x i).roster)
    (fun i => (x i).hs) r.length r.length r.gens he r.roster
  let n := fun i => (x i).alpha.points.length
  have hs := r.liftFin n
  exact Scan.table r.size (hs.transport hs (fun z => e z.1) (hr.liftFin n) Sigma.snd
    (Num.finIndex Γ n))

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
