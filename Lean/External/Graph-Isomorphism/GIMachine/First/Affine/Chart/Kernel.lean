module

public import GIMachine.First.Affine.Chart.Basic
public import GIMachine.First.Atom.Pointwise.Domain

@[expose] public section

/-!
# A relative centralizer from the computed chart action

The auxiliary permutation action supplies the first part of the base
in a pointwise stabilizer. The original faithful domain completes the
base and determines the final compression of the generators.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart

open Formula GI.Tables GI.Tables.Fixed

variable {a : ℕ} (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)

def Job.column (z : Job) : Radical.Column z.B a :=
  (Radical.Column.locate (locator r aut z.hd) z.step).1

structure ActionComputer : Prop where
  run : ∀ {α : Type} {Γ : Context α} (z : α → Job) (K : ∀ i, Node (z i).x),
    Input Γ z → Image.Given Γ (fun i => (z i).x) K →
      Num Γ (fun i => ((z i).column r aut).degree) ∧
      Image.PermList Γ (fun i => (K i).gens.map ((z i).column r aut).space.action.toPerm)

def Job.view (z : Job) : Atom.View where
  G := z.x.P
  X := Fin z.x.b
  D := {
    ρ := RightAction.ofPerm z.x.P.subtype
    faithful := by rw [RightAction.toPerm_ofPerm]; exact z.x.P.subtype_injective
    points := List.finRange z.x.b
    covers := List.mem_finRange
    nodup := List.nodup_finRange z.x.b }
  n := z.x.b
  e := Equiv.refl _
  order := List.map_id _

theorem kernel {α : Type} {Γ : Context α} (z : α → Job) (K : ∀ i, Node (z i).x)
    (c : ∀ i, Radical.Column (z i).B a)
    (hn : Num Γ (fun i => (z i).x.b)) (hk : Image.Given Γ (fun i => (z i).x) K)
    (hm : Num Γ (fun i => (c i).degree))
    (ht : Image.PermList Γ (fun i => (K i).gens.map (c i).space.action.toPerm)) :
    Image.Given Γ (fun i => (z i).x) (fun i => (c i).centralize (K i)) := by
  have result := Atom.Pointwise.kernelList (fun i => (z i).view) (fun i => (K i).gens)
    (Y := fun i => Fin (c i).degree) (fun i => (c i).space.action) (fun i => Equiv.refl _)
    (fun i => List.finRange (c i).degree) (fun _ => List.map_id _) hn hk hm ht
  apply Word.congr (result.compressed hn)
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact Window.compress_map (z i).x.P.subtype (z i).x.P.subtype_injective
    (Fibers.member_spec (z i).x.base) groupMember_spec _

theorem of_action (h : ActionComputer r aut) : CentralizerComputer r aut where
  run hd x B U K step hx hB hU hK := by
    let z := fun i => Job.mk _ (hd i) (x i) (B i) (U i) (step i)
    obtain ⟨hm,ht⟩ := h.run z K ⟨hx,hB,hU⟩ hK
    exact kernel z K (fun i => (z i).column r aut) hx.size hK hm ht

end GI.RAM.First.Affine.Chart
