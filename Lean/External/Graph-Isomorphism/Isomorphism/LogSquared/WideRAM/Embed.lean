module

public import Isomorphism.LogSquared.WideRAM.Coordinates

@[expose] public section

/-!
# The joint numbered image of the input coset

For a single row both outer permutations are identities. Each
generator retains its original position under both homomorphisms.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}

variable (hc : c.prices.bits = Origin.bits w p)

variable {a : ∀ i, (y i).Motion c w p}
open GI.Quartic.Large.Linear.Engine (Sample)

def lift (x : Job) (a : x.Motion c w p) :=
  (Wreath.map (Fin 1) a.data.embed).comp (Tables.Pair.embed x.j.cover.group)

def joint (x : Job) (a : x.Motion c w p) :=
  (x.raw hc a).onSource.comp (x.lift a)

theorem joint_table (sh : Shape Γ (fun i => (y i).raw hc (a i)))
    (g : ∀ i, (y i).j.cover.group)
    (t : Scan.Table Γ (fun i => (y i).j.cover.group.subtype (g i)))
    (l : Scan.Table Γ (fun i => (a i).perm (g i))) :
    Scan.Table Γ (fun i => (y i).joint hc (a i) (g i)) :=
  sh.pair (z := fun i => (y i).lift (a i) (g i))
    ⟨Scan.Table.identity (Num.const Γ 1),t.liftFin (fun _ => 1)⟩
    ⟨Scan.Table.identity (Num.const Γ 1),l.liftFin (fun _ => 1)⟩

theorem Access.joint_coset (ha : Access Γ y a) (hy : Reads Γ y)
    (x : ∀ i, GeneratorCoset (y i).j.cover.group)
    (hx : Word Γ (fun i => Pullback.coset (y i).j.cover.group.subtype (x i))) :
    Word Γ (fun i => Pullback.coset ((y i).joint hc (a i)) (x i)) := by
  let s := fun i => (x i).generators
  let k := fun i => (s i).length
  have sh := ha.shape hc hy
  obtain ⟨top,t⟩ := Pullback.parts (fun i => (y i).j.cover.group.subtype) x hy.input.n hx
  obtain ⟨aux,l⟩ := Pullback.parts (fun i => (a i).perm) x ha.size (ha.coset hy x hx)
  have ht := mapped (l := s) (f := fun i => (y i).j.cover.group.subtype) sh.top top
  have hl := mapped (l := s) (f := fun i => (a i).perm) ha.size aux
  have data := joint_table (y := fun z : Σ i, Fin (k i) => y z.1)
    (a := fun z => a z.1) hc (sh.liftFin k) (fun z => (s z.1).get z.2) ht hl
  have len : Num Γ k := top.count.congr fun _ => List.length_map _
  exact Word.append (Atom.Probe.mapTables (l := s) (fun i => (y i).joint hc (a i)) len data)
    (joint_table (y := y) (a := a) hc sh (fun i => (x i).rep) t l)

end Job

end GI.LogSquared.Wide.Wire
end
