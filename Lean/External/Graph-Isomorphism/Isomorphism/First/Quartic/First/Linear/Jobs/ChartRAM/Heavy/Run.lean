module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Descent
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Choice

@[expose] public section

/-!
# Deciding and recovering a heavy subgroup

First locate the heavy chief interval. If there is one, replay the
bounded descent and test the four inclusions. A successful test also
returns the generators needed to build its board.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Vector.Affine.Search GI.Abelian.Heavy

variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ (fun i => (v i).n)) (hg : Shown Γ v s)
    (A B U W : ∀ i, NodeAt (v i)) (ha : Shown Γ v (fun i => (A i).gens))
    (hb : Shown Γ v (fun i => (B i).gens)) (hu : Shown Γ v (fun i => (U i).gens))
    (hw : Shown Γ v (fun i => (W i).gens))


section Semantics

variable (u : Atom.View) (t : List u.G) (ht : listGroup t = ⊤) (D : NodeAt u)

def candidate (r : Compute.Row D) :=
  Compute.recover u.D t ht D r.lower r.upper (r.above.trans r.kind.strict.le)

theorem succeeds (r : Compute.Row D) (hr : Compute.choose u.D t ht D = some r) :
    (Compute.run u.D t ht D).isSome =
      Compute.test u.D D r.lower r.upper (candidate u t ht D r) t ht := by
  unfold Compute.run
  rw [hr]
  dsimp only [candidate]
  split <;> simp_all only [Option.isSome_some,Option.isSome_none,Bool.not_eq_true]

theorem fresh (W : NodeAt u) (hw : Compute.run u.D t ht D = some W) :
    ∃ r, Compute.choose u.D t ht D = some r ∧ candidate u t ht D r = W := by
  unfold Compute.run at hw
  split at hw
  · contradiction
  next r h =>
    dsimp only at hw
    split at hw
    · exact ⟨r,h,Option.some.inj hw⟩
    contradiction

end Semantics

include hn hg ha

theorem decided :
    Num Γ (fun i => bit ((Compute.run (v i).D (s i) (hs i) (A i)).isSome = true)) := by
  refine cases_word (empty v s hs hn hg A ha) ?_ ?_
  · apply Word.congr (Num.const _ 0).ones
    intro z
    simp [Compute.run,z.property,bit]
  let e := @Subtype.val α (fun i => Compute.choose (v i).D (s i) (hs i) (A i) ≠ none)
  choose r hr using fun i : {i // Compute.choose (v i).D (s i) (hs i) (A i) ≠ none} =>
    Option.ne_none_iff_exists'.mp i.property
  have h₁ := hn.reindex e
  have h₂ := hg.reindex e
  have h₃ := ha.reindex e
  let V := fun z => v (e z)
  let S := fun z => s (e z)
  let G := fun z => hs (e z)
  let D := fun z => A (e z)
  let B := fun z => (r z).lower
  let U := fun z => (r z).upper
  let W := fun z => candidate (V z) (S z) (G z) (D z) (r z)
  obtain ⟨hl,hu⟩ := endpoints V S G h₁ h₂ D h₃ r hr
  have hw := recover V S G h₁ h₂ D B U h₃ hl hu
    (fun z => (r z).above.trans (r z).kind.strict.le)
  apply Word.congr (test V S G h₁ h₂ D B U W h₃ hl hu hw).ones
  intro z
  exact congrArg (fun b => ones (bit (b = true))) (succeeds _ _ _ _ _ (hr z)).symm

theorem accepted (hW : ∀ i, Compute.run (v i).D (s i) (hs i) (A i) = some (W i)) :
    Shown Γ v (fun i => (W i).gens) := by
  choose r hrhe using fun i => fresh _ _ _ _ _ (hW i)
  obtain ⟨hl,hu⟩ := endpoints v s hs hn hg A ha r (fun i => (hrhe i).1)
  have hw := recover v s hs hn hg A (fun i => (r i).lower) (fun i => (r i).upper)
    ha hl hu (fun i => (r i).above.trans (r i).kind.strict.le)
  apply Word.congr hw
  intro i
  exact congrArg (fun b : NodeAt (v i) => (Codec.permutation _).list.put
    (b.gens.map (v i).act)) (hrhe i).2

end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

