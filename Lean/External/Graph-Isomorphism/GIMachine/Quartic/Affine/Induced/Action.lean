module

public import GIMachine.Quartic.Affine.Induced.Wire
public import GIMachine.Quartic.Affine.Induced.Wreath
public import GIMachine.Quartic.Affine.Advance.Map

@[expose] public section

/-!
# The correlated column on the short domain

Every row transporter is evaluated in the final quotient by the
paired generator tables. Numbering the resulting wreath element
yields the exact action used by the short intersection.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.Position.Batches
open GI.RAM.Quartic GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {a R : α → ℕ} {C : ∀ i, (M i).Chain (a i) (R i)}

variable (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i)) (k : ChainData Γ u C)

include h v k

theorem local_image (j : ∀ i, (C i).last.Row) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Scan.Table Γ (fun i => (C i).packed.map ((C i).last.route (j i) (g i))) :=
  Principal.mapAt k.recorded.child (fun i => (v i).child (C i).last)
    (fun i => (C i).packed.map) k.packed.size k.packed.maps
    (fun i => (C i).last.route (j i) (g i)) (route h v k.recorded j hj g hg)

theorem action (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Scan.Table Γ (fun i => (C i).action (g i)) := by
  let q := fun i => (C i).last.reps.length
  have ho := outer h v k.recorded g hg
  have hj := (ho.liftFin q).apply (j := Sigma.snd) (Num.finIndex Γ q)
  exact wreath (fun i => (C i).induce (g i)) k.packed.size (count h v k.recorded)
    ho (local_image (h.liftFin q) (fun z => v z.1) (k.liftFin q)
      (fun z => (C z.1).last.outer.toPerm (g z.1) z.2) hj
      (fun z => g z.1) (hg.liftFin q))

theorem actions : PermList Γ (fun i => (M i).gens.map (C i).action) := by
  let n := fun i => (M i).gens.length
  exact Atom.Probe.mapTables (l := fun i => (M i).gens) (fun i => (C i).action) h.count
    (action (h.liftFin n) (fun z => v z.1) (k.liftFin n)
      (fun z => (M z.1).gens.get z.2)
      ((h.liftFin n).generator Sigma.snd (Num.finIndex Γ n)))

end GI.RAM.First.Quartic.Inflation.Affine.Induced
