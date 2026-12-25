module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Locate
public import GIMachine.First.Affine.Chart.Locate.Subgroup.Derived
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Detecting solvability from a test for the invisible kernel
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

namespace Step

open GI.Position.Batches GI.Vector.Homogeneous.Terminal.Radical
open GI.RAM.First.Quartic.Inflation.Affine

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (B : ∀ i, Level (v i))

theorem terminal (hn : Num Γ (fun i => (v i).n)) (hb : Nonprincipal.Given Γ v B) :
    PermList Γ (fun i => (terminalList (v i).D.ρ (B i).gens (v i).D.points).map (v i).act) := by
  let w := fun i => (v i).restrict (listGroup (B i).gens)
  let l := fun i => internal (B i).gens
  have h : PermList Γ (fun i => (l i).map (w i).act) := by
    apply Word.congr hb
    intro i
    apply congrArg (Codec.permutation (v i).n).list.put
    exact ((List.map_map (l := l i) (f := (listGroup (B i).gens).subtype)
      (g := (v i).act)).symm.trans (congrArg (List.map (v i).act) (internal_map _))).symm
  have size := hn.congr (fun i => (v i).size.symm)
  have hd := Affine.Chart.Locate.Subgroup.derived_word w l _ hn h (size.mul size)
  apply Word.congr hd
  intro i
  apply congrArg (Codec.permutation (v i).n).list.put
  exact (List.map_map (f := (listGroup (B i).gens).subtype) (g := (v i).act)).symm

theorem solvable {L : α → Type} [∀ i, Group (L i)] (π : ∀ i, (v i).G →* L i)
    (hn : Num Γ (fun i => (v i).n)) (hb : Nonprincipal.Given Γ v B)
    (ht : KernelTest Γ v π) :
    Num Γ (fun i => bit (Group.IsSolvable ((B i).group.map (π i)))) := by
  let l := fun i => terminalList (v i).D.ρ (B i).gens (v i).D.points
  let n := fun i => (l i).length
  have h := terminal v B hn hb
  have hx := ht (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
    (fun z => (l z.1).get z.2) (Atom.Probe.read v l hn h)
  apply (First.Quartic.LabelScheme.bit_forall
    (q := fun i j => π i ((l i).get j) = 1) (Atom.Probe.length v l h) hx).congr
  intro i
  apply congrArg bit
  apply propext
  rw [← criterion (v i).D (π i),← (B i).generated,
    ← terminalList_correct (v i).D.ρ (B i).gens (v i).D.points (v i).D.faithful (v i).D.covers]
  change (∀ j, π i ((l i).get j) = 1) ↔ listGroup (l i) ≤ (π i).ker
  rw [listGroup,Subgroup.closure_le]
  constructor
  · intro all g hg
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
    exact all j
  exact fun test j => test (List.get_mem _ j)

end Step

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
