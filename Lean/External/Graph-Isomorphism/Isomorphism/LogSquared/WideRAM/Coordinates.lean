module

public import Isomorphism.LogSquared.WideRAM.OneCall
public import Isomorphism.LogSquared.WideRAM.Packing
public import Isomorphism.First.Quartic.First.Linear.Engine.Payload
public import Isomorphism.First.Quartic.Ordinary.Pairs.Packet

@[expose] public section

/-!
# The two columns of a single row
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

theorem Reads.input (h : Reads Γ y) :
    GI.Quartic.Large.Linear.Engine.Input Γ (fun i => (y i).sample) :=
  GI.Quartic.Large.Linear.Engine.parse h.packet

theorem Access.table (ha : Access Γ y a) (hy : Reads Γ y) (g : ∀ i, (y i).j.cover.group)
    (hg : Scan.Table Γ (fun i => (y i).j.cover.group.subtype (g i))) :
    Scan.Table Γ (fun i => (a i).perm (g i)) := by
  have h := ha.image id (fun i => [g i]) hy.packet
    ((PermList.empty (fun i => (y i).j.degree)).cons hg)
  apply h.data.congr
  intro i
  exact List.append_nil _

theorem Access.coset (ha : Access Γ y a) (hy : Reads Γ y)
    (x : ∀ i, GeneratorCoset (y i).j.cover.group)
    (hx : Word Γ (fun i => Pullback.coset (y i).j.cover.group.subtype (x i))) :
    Word Γ (fun i => Pullback.coset (a i).perm (x i)) := by
  obtain ⟨g,t⟩ := Pullback.parts (fun i => (y i).j.cover.group.subtype) x hy.input.n hx
  exact Word.append (ha.image id (fun i => (x i).generators) hy.packet g)
    (ha.table hy (fun i => (x i).rep) t)

def raw (x : Job) (a : x.Motion c w p) :=
  a.data.ticket (Room.copy x.j.left) (Room.copy x.j.right) le_rfl (a.ready hc).one.limit

theorem Access.shape (ha : Access Γ y a) (hy : Reads Γ y) :
    Shape Γ (fun i => (y i).raw hc (a i)) :=
  ⟨Num.const Γ 1,hy.input.n,ha.size⟩

end Job

end GI.LogSquared.Wide.Wire
end
