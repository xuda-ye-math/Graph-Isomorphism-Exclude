module

public import GIMachine.Quartic.Solvable.Selection.Pick

@[expose] public section

/-!
# Derived subgroups of a restricted permutation cover

The first successful inclusion test determines an index in the derived
series. Its predecessor is used to form precisely the selected layer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

variable {a c : ∀ i, List (F i).N.G} {k : α → ℕ}

theorem card (h : Data Γ F) : Num Γ (fun i => Fintype.card (F i).P) :=
  h.degree.congr (fun i => (F i).size.symm)

theorem residual (h : Data Γ F) : Gens Γ F (fun i => (F i).N.residualList) :=
  Affine.Chart.Locate.Subgroup.derived_word (fun i => (F i).view) _ _ h.degree h.gens ((card h).mul (card h))

theorem derived (h : Data Γ F) (hc : Gens Γ F c) (hk : Num Γ k) :
    Gens Γ F (fun i => (F i).N.derived (c i) (k i)) := by
  apply Gens.project (l := c)
  exact Affine.Chart.Locate.Subgroup.derived_word (fun i => ((F i).restrict (c i)).view)
    (fun i => ((F i).N.restrict (c i)).gens) k h.degree hc.restricted hk

theorem firstIndex {p : α → ℕ → Bool} {m : α → ℕ}
    (hm : Num Γ m)
    (hp : Num (Γ.bindFin m) (fun z => bit (p z.1 z.2.val = true))) :
    Num Γ (fun i => ((List.range (m i)).find? (p i)).getD 0) := by
  let xs := fun i => List.range (m i)
  let t := fun i => (xs i).length
  have sizes : Num Γ t := hm.congr (fun _ => List.length_range.symm)
  have idx : Num (Γ.bindFin t) (fun z => (xs z.1).get z.2) := by
    apply (Num.finIndex Γ t).congr
    intro z
    simp only [xs,List.get_eq_getElem,List.getElem_range]
  have test : Num (Γ.bindFin t) (fun z => bit (p z.1 ((xs z.1).get z.2) = true)) := by
    let e := fun z : Σ i, Fin (t i) =>
      (⟨z.1,⟨z.2.val,by simpa only [t,xs,List.length_range] using z.2.isLt⟩⟩ : Σ i, Fin (m i))
    apply (hp.pull e id (by intro j z; cases j <;> rfl)).congr
    intro z
    simp only [e,xs,List.get_eq_getElem,List.getElem_range]
  have answer := pick xs p (fun _ => Codec.nat.put) sizes test idx.put (Num.const Γ 0).put
  have full : Word Γ (fun i => Codec.nat.put (((List.range (m i)).find? (p i)).getD 0) ++ []) := by
    apply answer.congr
    intro i
    dsimp only [xs]
    rw [List.append_nil]
    cases (List.range (m i)).find? (p i) <;> rfl
  exact (First.Labels.readNat full).1

theorem last (h : Data Γ F) (ha : Gens Γ F a) (hc : Gens Γ F c) (hk : Num Γ k) :
    Num Γ (fun i => (F i).N.last (a i) (c i) (k i)) := by
  let t := fun i => k i + 1
  have d := h.liftFin t
  exact firstIndex (p := fun i j => (F i).N.contains (a i) ((F i).N.derived (c i) j))
    (hk.add (Num.const Γ 1)) ((ha.liftFin t).contains
      (derived d (hc.liftFin t) (Num.finIndex Γ t)) d.degree)

theorem layerRows (h : Data Γ F) (ha : Gens Γ F a) (hc : Gens Γ F c) :
    Gens Γ F (fun i => (F i).N.layerRows (a i) (c i)) := by
  have k := last h ha hc ((card h).mul (card h))
  exact (ha.append (derived h hc (k.sub (Num.const Γ 1)))).compact h.degree

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
