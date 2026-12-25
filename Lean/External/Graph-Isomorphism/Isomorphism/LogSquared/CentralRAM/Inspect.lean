module

public import Isomorphism.LogSquared.CentralRAM.Tags

@[expose] public section

/-! # Printing each active quotient together with the next ordered kernel -/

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
open GI.RAM.Quartic.Aligned.Common
namespace Position
variable (main : GI.CFSG) (r : ℕ) {u : Leaf j} (z : Position u)
variable {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} {q : ∀ i, Position (v i)} (h : ScanInput Γ v)

def report := layerCode u.u z.verdict
variable (hk : Word Γ (fun i => (q i).state)) (hw : Word Γ (fun i => (q i).report))
include h

include hk in
theorem inspect : Word Γ (fun i => (q i).report) :=
  Principal.search Inspect.inspectLayer h.data (fun i => (v i).view)
    (fun i => (q i).node) (fun i => (v i).hs) (fun i => (v i).hn) hk

include hk in
theorem output (A : ∀ i, (q i).Test r)
    (e : ∀ i, (q i).chosen main r = .more (A i))
    (ha : Word Γ (fun i => layer (A i))) :
    Word Γ (fun i => (q i).written main r) := by
  have hr := readNat (n := fun i => (A i).val.quotient.size) (x := fun i =>
    (Codec.permutation (A i).val.quotient.size).list.put
      ((v i).M.gens.map (A i).val.quotient.map)) ha
  have hn := Principal.nextRows (a := fun _ => Chief.tablePower) (R := fun _ => r)
    h.data (fun i => (v i).view) (fun i => (q i).node) (fun i => (A i).val) hk hr.1 hr.2
  apply (addTag false (writePair hn ha)).congr
  intro i
  rw [written,e]
  rfl

include hk hw in
theorem onAbelian (A : ∀ i, (v i).M.AbelianLayer (q i).node)
    (e : ∀ i, (q i).verdict = .abelian (A i)) :
    Word Γ (fun i => (q i).written main r) := by
  let _ : ∀ i, Nontrivial (v i).M.V := fun i => (v i).M.dimension_pos_iff.mp (v i).hn
  have hb : Word Γ (fun i => Driver.frame (gens (v i).u (A i).lower) ++ (gens (v i).u (A i).upper)) := by
    apply (strip (strip hw)).congr
    intro i
    rw [report,e]
    rfl
  refine output main r h hk (fun i => Central.commutative (field (v i)) (A i)) ?_ ?_
  · intro i
    rw [chosen,e]
    rfl
  exact Abelian.read h.data (fun i => (v i).view) (fun i => field (v i)) A
    (Fields.split hb).2 (fun i => (v i).hd) r

include hk hw in
theorem onPerfect (A : ∀ i, (v i).M.PerfectLayer (q i).node)
    (e : ∀ i, (q i).verdict = .perfect (A i)) :
    Word Γ (fun i => (q i).written main r) := by
  let _ : ∀ i, Nontrivial (v i).M.V := fun i => (v i).M.dimension_pos_iff.mp (v i).hn
  have hb : Word Γ (fun i => Driver.frame (gens (v i).u (A i).w.lower) ++
      (Driver.frame (gens (v i).u (A i).w.upper) ++
        ((Codec.permutation (v i).m).put ((v i).u (A i).w.seed)))) := by
    apply (strip (strip hw)).congr
    intro i
    rw [report,e]
    rfl
  refine output main r h hk
    (fun i => Central.semisimple (field (v i)) (v i).hs (A i) main) ?_ ?_
  · intro i
    rw [chosen,e]
    rfl
  obtain ⟨lo,hg⟩ := Fields.split hb
  obtain ⟨hi,g⟩ := Fields.split hg
  exact Perfect.read h.data (fun i => (v i).view) A lo hi g h.degree h.scale
    (fun i => field (v i)) (fun i => (v i).hs) (fun i => (v i).hd) main r

end Position

end GI.LogSquared.CentralRAM
end
