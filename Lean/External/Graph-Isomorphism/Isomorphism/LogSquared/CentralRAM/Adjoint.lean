module

public import Isomorphism.LogSquared.CentralRAM.Layer
public import Isomorphism.LogSquared.DisplacementRAM.Walk

@[expose] public section

/-! # Marked perfect seeds use the same ordered input cover -/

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

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
namespace Perfect

def source [DecidableEq P] {n : ℕ} {t : N.G →* Perm n} (v : Descent.View N t)
    (U : N.PerfectLayer K) : Marked.Source where
  p := p
  d := d
  m := n
  P := P
  N := N.adjointFrame
  act := t
  view := ⟨v.e,v.points,v.action⟩
  x := N.adjointJob
  w := U.w

variable {ι δ m : α → ℕ} [∀ i, Fact (ι i).Prime] {Y : α → Type} [∀ i, Fintype (Y i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (ι i) (Y i) (δ i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))

variable [∀ i, DecidableEq (Y i)] {H : ∀ i, (M i).NormalNode}
    (A : ∀ i, (M i).PerfectLayer (H i))
    (lo : PermList Γ (fun i => (A i).w.lower.gens.map (u i)))
    (hi : PermList Γ (fun i => (A i).w.upper.gens.map (u i)))
    (g : Scan.Table Γ (fun i => u i (A i).w.seed))
    (hd : Num Γ δ) (hp : Num Γ (fun i => (Scales.mk (δ i)).P))

include h v lo hi g hd hp

theorem quotient (main : CFSG) :
    Word Γ (fun i => emit (Central.perfect (A i) main).val) := by
  let z := fun i => source (v i) (A i)
  have t : Marked.Data Γ z :=
    ⟨⟨⟨fun i => ⟨(z i).view⟩,h.degree,h.perms,lo,hi,g⟩⟩,hd,hp⟩
  let n := fun i => (M i).gens.length
  apply Word.append (t.count main).put
  apply Atom.Probe.mapTables (l := fun i => (M i).gens)
    (fun i => (Central.perfect (A i) main).val.map) h.count
  exact (t.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)).action main
    (fun i => (M i.1).gens.get i.2) ((h.liftFin n).generator Sigma.snd (Num.finIndex Γ n))

theorem read [∀ i, Nontrivial (M i).V] (he : ∀ i, IsField ((M i).action.intertwiners ⊤))
    (hs : ∀ i, (M i).action.Simple) (small : ∀ i, 5 ≤ δ i) (main : CFSG) (r : ℕ) :
    Word Γ (fun i => layer (Central.semisimple (r := r) (he i) (hs i) (A i) main)) :=
  (quotient h v A lo hi g hd hp main).congr fun i => (perfect _ _ (small i) _ _).symm

end Perfect

end GI.LogSquared.CentralRAM
end
