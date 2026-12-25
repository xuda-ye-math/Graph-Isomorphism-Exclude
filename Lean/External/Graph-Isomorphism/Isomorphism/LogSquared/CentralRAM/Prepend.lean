module

public import Isomorphism.LogSquared.CentralRAM.Progress

@[expose] public section

/-! # Concatenating two compact actions on the original generator order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Position
variable (main : GI.CFSG) (r : ℕ) {u : Leaf j} (z : Position u)
variable {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} {q : ∀ i, Position (v i)} (h : ScanInput Γ v)
variable (A : ∀ i, (q i).Test r) (e : ∀ i, (q i).chosen main r = .more (A i))
    (ha : Word Γ (fun i => layer (A i)))
    (hb : Word Γ (fun i => ((q i).child r (A i)).answer main r))

include ha hb e in
theorem combine (B : ∀ i, Pack ((q i).child r (A i)).node Chief.tablePower r)
    (he : ∀ i, ((q i).child r (A i)).result main r = .packed (B i)) :
    Word Γ (fun i => (q i).answer main r) := by
  have l := readNat (n := fun i => (A i).val.quotient.size) (x := fun i =>
    (Codec.permutation (A i).val.quotient.size).list.put
      ((v i).M.gens.map (A i).val.quotient.map)) ha
  have t : Word Γ (fun i => packedRows (v i).M.gens (B i).val.map) := by
    apply (strip hb).congr
    intro i
    rw [answer,he]
    rfl
  have m := readNat t
  have direct := SumRows.direct (fun i => (v i).M.gens) (fun i => (A i).val.quotient.map)
    (fun i => (B i).val.map) l.1 m.1 l.2 m.2
  apply (addTag true ((l.1.add m.1).put.append direct)).congr
  intro i
  rw [answer,unfold_result,e,resolve,he]
  rfl

include e ha hb in
theorem aggregate : Word Γ (fun i => (q i).answer main r) := by
  apply branch hb
  · intro β f hf
    have pick (i : β) : ∃ B, ((q (f i)).child r (A (f i))).result main r = .packed B := by
      have x := hf i
      cases t : ((q (f i)).child r (A (f i))).result main r <;>
        simp [answer,t,atExit] at x ⊢
    choose B he using pick
    exact combine main r (q := fun i => q (f i)) (fun i => A (f i)) (fun i => e (f i))
      (ha.reindex f) (hb.reindex f) B he
  · intro β f hf
    apply (hb.reindex f).congr
    intro i
    have x := hf i
    rw [answer,unfold_result,e,resolve]
    simp only [Function.comp_apply,answer]
    cases t : ((q (f i)).child r (A (f i))).result main r <;> simp [answer,t,atExit] at x
    rfl

include h in
theorem backward (hk : Word Γ (fun i => (q i).state))
    (hx : Word Γ (fun i => ((q i).advance main r).answer main r)) :
    Word Γ (fun i => (q i).answer main r) := by
  have t := write main r h hk
  apply branch t
  · intro β f hf
    exact finish main r (reindexed h f) (hk.reindex f) (fun i => onStop main r _ (hf i))
  · intro β f hf
    choose C hc using fun i => onMore main r _ (hf i)
    have hl := (childRows main r (q := fun i => q (f i)) (t.reindex f) C hc).2
    refine aggregate main r (q := fun i => q (f i)) C hc hl ?_
    apply (hx.reindex f).congr
    intro i
    simp only [Function.comp_apply,advance,hc]
    rfl

end Position

end GI.LogSquared.CentralRAM
end
