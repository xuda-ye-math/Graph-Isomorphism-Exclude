module

public import GIMachine.Quartic.Solvable.Selection.Kernels
public import GIMachine.Quartic.Solvable.Selection.Units

@[expose] public section

/-!
# Computing the alternating commutator characters

The character indexed by x sends y to the linear image of their
commutator. Operator coordinates use the right action and therefore
evaluate the inverse commutator. No expression in the scalar generators
is required.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open scoped commutatorElement
open Subgroup

theorem inverseTable (h : Data Γ F) (g : ∀ i, (F i).N.G)
    (hg : Scan.Table Γ (fun i => (F i).act (g i))) :
    Scan.Table Γ (fun i => (F i).act (g i)⁻¹) :=
  Word.congr (hg.inv h.degree) (fun i =>
    congrArg (Codec.permutation _).put (map_inv (F i).act (g i)).symm)

theorem commutatorTable (h : Data Γ F) (g t : ∀ i, (F i).N.G)
    (hg : Scan.Table Γ (fun i => (F i).act (g i)))
    (ht : Scan.Table Γ (fun i => (F i).act (t i))) :
    Scan.Table Γ (fun i => (F i).act ⁅g i,t i⁆⁻¹) := by
  apply inverseTable h (fun i => ⁅g i,t i⁆)
  exact productTable h (fun i => g i * t i * (g i)⁻¹) (fun i => (t i)⁻¹)
    (productTable h (fun i => g i * t i) (fun i => (g i)⁻¹) (productTable h g t hg ht)
      (inverseTable h g hg)) (inverseTable h t ht)

private def index (B : Frame) (a d : List B.N.G)
    (hd : ⁅listGroup d,listGroup d⁆ ≤ listGroup a)
    (hc : listGroup a ≤ B.N.central (listGroup d))
    (j : Fin (B.N.characters a d hd hc).length) : Fin d.length :=
  j.cast (B.N.characters_length a d hd hc)

private theorem value (B : Frame) (a d : List B.N.G)
    (hd : ⁅listGroup d,listGroup d⁆ ≤ listGroup a)
    (hc : listGroup a ≤ B.N.central (listGroup d))
    (j : Fin (B.N.characters a d hd hc).length) (y : listGroup d) :
    (((B.N.characters a d hd hc).get j) y).val.val =
      B.N.action.act ⁅d.get (index B a d hd hc j),y.val⁆⁻¹ := by
  rw [List.get_eq_getElem]
  simp only [Dispatch.Frame.characters,List.getElem_map,List.getElem_attach]
  rfl

variable {a d : ∀ i, List (F i).N.G}

theorem characters (ev : Evaluates) (h : Data Γ F) (hs : Gens Γ F d)
    (hd : ∀ i, ⁅listGroup (d i),listGroup (d i)⁆ ≤ listGroup (a i))
    (hc : ∀ i, listGroup (a i) ≤ (F i).N.central (listGroup (d i))) :
    ReadList Γ (fun i => (F i).restrict (d i)) (fun i => scalar (F i) (a i))
      (fun i => (F i).N.characters (a i) (d i) (hd i) (hc i)) := by
  intro β Δ e inc j hj γ Θ f inc' y hy
  let idx := fun z => index (F (e z)) (a (e z)) (d (e z)) (hd (e z)) (hc (e z)) (j z)
  have hx := Atom.Probe.get (l := fun z => d (e z)) (f := fun z => (F (e z)).act)
    (hs.pull e inc.port inc.value) (h.degree.weaken inc) (i := idx) hj
  let x := fun z => (d (e (f z))).get (idx (f z))
  let t : ∀ z, (F (e (f z))).N.G := fun z => (y z).val
  have data := (h.pull e inc.port inc.value).pull f inc'.port inc'.value
  have comm := commutatorTable data x t (Word.weaken hx inc') hy
  exact scalarImage ev data (fun z => a (e (f z)))
    (fun z => ((F (e (f z))).N.characters (a (e (f z))) (d (e (f z))) (hd (e (f z))) (hc (e (f z)))).get
      (j (f z)) (y z))
    (fun z => ⁅x z,t z⁆⁻¹) comm (fun z => value _ _ _ _ _ _ _)

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
