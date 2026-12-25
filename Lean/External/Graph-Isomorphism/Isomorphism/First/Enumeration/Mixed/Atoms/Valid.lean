module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Partition
public import Isomorphism.First.Enumeration.Mixed.Atoms.Signal

@[expose] public section

/-!
# Membership at the fixed slots, in their natural letter orders
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief.AtomRow

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}
    (z : C.AtomRow)

private theorem projected {H I : Type} [Group H] {Ω : I → Type} [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (Ω i)] (B : ∀ i, Fin 4 → Finset (Ω i))
    (J : ∀ i, Subgroup (Perm (Ω i))) (f : H →* Perm I)
    (u : ∀ i, f.ker →* formal (B i) (J i)) (g : f.ker) :
    g.val ∈ branch B J f u ↔ ∀ i, u i g ∈ retained (B i) (J i) :=
  ⟨fun h => (mem_restrict B J u g).mp (branch_fixed B J f u ⟨g.val,h⟩),
    fun h => ⟨g,(mem_restrict B J u g).mpr h,rfl⟩⟩

def passesAt {n : ℕ} (B : Fin 4 → Finset (Fin n)) (J : Subgroup (Perm (Fin n)))
    (x : stabilizer B J) : Prop := toFormal B J x ∈ retained B J

abbrev reports (g : z.f.ker) (j : z.Big) := z.q j (z.split.atFix j g)

def validAt (g : z.f.ker) (j : z.Big) := passesAt (z.labels j) (z.J j) (z.reports g j)

theorem valid_iff (g : z.f.ker) : g.val ∈ z.subgroup ↔ ∀ j, z.validAt g j :=
  projected z.labels z.J z.f z.u g

end GI.Vector.Affine.Frame.Chief.AtomRow

end

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

open Formula Image GI.Vector.Source.Atoms GI.Vector.Affine.Frame.Chief.AtomRow Equiv

theorem Table.passesAt {α : Type} {Γ : Context α} {n : α → ℕ}
    {B : ∀ i, Fin 4 → Finset (Fin (n i))} (h : Table Γ B)
    (J : ∀ i, Subgroup (Perm (Fin (n i)))) (g : ∀ i, stabilizer (B i) (J i))
    (hg : Scan.Table Γ (fun i => (g i).val)) :
    Num Γ (fun i => bit (GI.Vector.Affine.Frame.Chief.AtomRow.passesAt (B i) (J i) (g i))) :=
  h.accepts (J := J) (g := g) hg

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms
