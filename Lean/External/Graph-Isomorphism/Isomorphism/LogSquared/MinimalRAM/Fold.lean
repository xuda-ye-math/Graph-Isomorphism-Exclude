module

public import Isomorphism.LogSquared.MinimalRAM.Block

@[expose] public section

/-! # A bounded product of separately computed permutations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



theorem multiply {α : Type} {Γ : Context α} {n : α → ℕ} {X : α → Type}
    (l : ∀ i, List (X i)) (f : ∀ i, X i → Perm (n i)) (hn : Num Γ n)
    (hk : Num Γ (fun i => (l i).length))
    (items : Scan.Table (Γ.bindFin fun i => (l i).length) (fun z => f z.1 ((l z.1).get z.2))) :
    Scan.Table Γ (fun i => ((l i).map (f i)).prod) := by
  let k := fun i => (l i).length
  let t := fun i j => (((l i).take j).map (f i)).prod
  let v := fun i j => (Codec.permutation (n i)).put (t i j)
  let Δ := (Γ.bindFin k).adjoin (fun z => v z.1 z.2.val)
  have e : Inclusion (Γ.bindFin k) Δ id := ⟨some,fun _ _ => rfl⟩
  have r : Scan.Table Δ (fun z => t z.1 z.2.val) := Word.input Δ none
  have a : Scan.Table Δ (fun z => f z.1 ((l z.1).get z.2)) := Word.weaken items e
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    apply Word.congr (r.mul a ((hn.liftFin k).weaken e))
    intro z
    simp only [v,t,List.take_succ_eq_append_getElem z.2.isLt,List.map_append,List.prod_append,
      List.map_singleton,List.prod_singleton,List.get_eq_getElem]
  have d := hn.add (Num.const _ 1)
  have cap := (d.mul d).congr (fun i => (pow_two (n i+1)).symm)
  have start : Word Γ (fun i => v i 0) := Scan.Table.identity hn
  apply (Word.iterateFin (v := v) start hk next cap (fun _ _ _ => permutation_size _)).congr
  intro i
  simp only [v,t,List.take_length]

end GI.LogSquared.MinimalRAM
end
