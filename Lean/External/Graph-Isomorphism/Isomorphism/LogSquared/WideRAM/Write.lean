module

public import Isomorphism.LogSquared.WideRAM.Extend

@[expose] public section

/-!
# Exact request bytes on both successful branches

The prescribed kernel generators become the top relations. The original
denominator remains available for use after the return.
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

theorem Access.letters (ha : Access Γ y a) (hy : Reads Γ y) :
    PermList Γ (fun i => ((y i).raw hc (a i)).relations.map ((y i).raw hc (a i)).onSource) :=
  top_relations (ha.shape hc hy) hy.gen

theorem Access.operand (ha : Access Γ y a) (hy : Reads Γ y)
    (x : ∀ i, GeneratorCoset (y i).j.cover.group)
    (hx : Word Γ (fun i => Pullback.coset (y i).j.cover.group.subtype (x i))) :
    Word Γ (fun i => Pullback.coset ((y i).raw hc (a i)).onSource
      ((a i).data.operand (Room.copy (x i)))) := by
  let u := fun i => ((y i).raw hc (a i)).onSource
  have h := ha.joint_coset hc hy x hx
  apply close_word u (fun i => (a i).data.rels 1)
    (fun i => (Room.copy (x i)).project (Wreath.map (Fin 1) (a i).data.embed))
    (ha.shape hc hy).degree (ha.letters hc hy)
  apply h.congr
  intro i
  simp only [joint,lift,Room.copy,Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

theorem Access.unpacked (ha : Access Γ y a) (hy : Reads Γ y) :
    Word Γ (fun i => ((y i).raw hc (a i)).encode) := by
  have h := hy.input
  have g := ha.image id (fun i => (y i).j.cover.generators) hy.packet h.generators
  apply GI.Quartic.TableRAM.encode (ha.shape hc hy) h.generators hy.gen
    (PermList.empty _) _ (ha.operand hc hy (fun i => (y i).j.left) h.left)
      (ha.operand hc hy (fun i => (y i).j.right) h.right)
  apply Word.congr g
  intro i
  change _ = (Codec.permutation _).list.put
    (((y i).j.cover.generators.map (a i).perm.rangeRestrict).map (a i).perm.range.subtype)
  rw [List.map_map]
  rfl

theorem Access.write (ha : Access Γ y a) (hy : Reads Γ y) :
    Word Γ (fun i => ((y i).ticket hc (a i)).val.encode) :=
  packed_word (u := fun i => (y i).raw hc (a i)) (ha.unpacked hc hy)

end Job

end GI.LogSquared.Wide.Wire
end
