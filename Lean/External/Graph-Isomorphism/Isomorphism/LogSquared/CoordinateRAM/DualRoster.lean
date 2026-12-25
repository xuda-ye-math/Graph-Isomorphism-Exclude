module

public import Isomorphism.LogSquared.CoordinateRAM.DualMatches
public import Isomorphism.LogSquared.CoordinateRAM.FormBuild

@[expose] public section

/-! # Read covectors on the original ordered list of permutation representatives -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.LogSquared.Classical.Natural GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.RAM.First.Affine.Chart Submodule
variable {G J : α → Type} [∀ i, Group (G i)] [∀ i, Group (J i)]
    {m : α → ℕ} {π : ∀ i, G i →* J i} {u : ∀ i, G i →* Perm (m i)}
    {Q : ∀ i, ProjectiveRight (K i) (J i) (V i)}
    {x : ∀ i, Dual (K i) (V i)}
variable {s : ∀ i, List (G i)}

theorem memberAt (hm : Num Γ m)
    (hs : PermList Γ (fun i => (s i).map (u i))) (j : ∀ i, Fin (s i).length)
    (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => u i ((s i).get (j i))) := by
  let k := fun i => (j i).cast (List.length_map (u i)).symm
  apply Word.congr (hs.get hm (i := k) hj)
  intro i
  simp only [k,List.get_eq_getElem,List.getElem_map]
  rfl

theorem roster (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (hm : Num Γ m)
    (inv : InverseTable Γ c b π u Q) (hx : Entries Γ c b x)
    (hs : PermList Γ (fun i => (s i).map (u i))) :
    FormList Γ c b (fun i => (s i).map (fun g => (dualAction (Q i)).act (π i g) (x i))) := by
  have hlen : Num Γ (fun i => (s i).length) := hs.count.congr fun _ => List.length_map _
  let f := fun i j => (dualAction (Q i)).act (π i ((s i).get j)) (x i)
  have h : FormList Γ c b (fun i => List.ofFn (f i)) := by
    refine ofFunction (b := b) f hlen ?_
    intro β Δ e v r t hr ht
    have hg := memberAt (s := fun z => s (e z)) (u := fun z => u (e z))
      (hm.weaken v) (Word.weaken hs v) r hr
    exact dualEntries hc hn inv hx e v (fun z => (s (e z)).get (r z)) hg
      (Δ := Δ) id ⟨id,fun _ _ => rfl⟩ t ht
  apply h.transport
  intro i
  have he := congrArg (List.map (fun g => (dualAction (Q i)).act (π i g) (x i)))
    (List.ofFn_get (s i))
  rw [List.map_ofFn] at he
  exact he

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
