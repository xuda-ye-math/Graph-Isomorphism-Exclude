module

public import GIMachine.First.Atom.General.Orbits.Test
public import GIMachine.Graph.Rooted.Formula.Substitution
public import GITheory.Table.Fixed.OrbitLayer

@[expose] public section

/-!
# Testing kernel orbits of a second action

The faithful action stores group elements. The second action on the
simple positions is used only to test which points are reached. Its
kernel can be nontrivial and the set of positions may be empty.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Orbits

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Tables
open GI.RAM.First.Atom.General.Orbits (Later witness)

structure System where
  v : Atom.View
  n : ℕ
  ρ : RightAction v.G (Fin n)
  U : Subgroup v.G
  [normal : U.Normal]
  gens : List v.G
  generates : listGroup gens = U

attribute [instance] System.normal

namespace System

variable (z : System)

abbrev L := Fixed.OrbitLayer.build z.ρ z.gens z.generates

abbrev labels :=
  let _ := Fixed.OrbitLayer.test z.ρ z.gens z.generates
  BlockIndex.code (z.ρ.orbitPartition z.U)

def lifts (a : Fin z.n) := Sift.orbitReps z.ρ a z.gens

theorem same (a b : Fin z.n) :
    z.labels a = z.labels b ↔
      ∃ i : Fin (z.lifts a).length,
        (z.ρ.act a ((z.lifts a).get i)).val = b.val := by
  let _ := Fixed.OrbitLayer.test z.ρ z.gens z.generates
  unfold labels
  rw [BlockIndex.code_eq,← Fixed.OrbitLayer.orbit_iff _ _ z.generates]
  exact List.mem_map.trans ⟨fun ⟨g,hg,he⟩ => by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨i,congrArg Fin.val he⟩,fun ⟨i,h⟩ => ⟨_,List.get_mem _ i,Fin.ext h⟩⟩

end System

variable {α : Type} {Γ : Formula.Context α} {z : α → System}

structure Known (Γ : Formula.Context α) (z : α → System) : Prop where
  degree : Num Γ (fun i => (z i).v.n)
  positions : Num Γ (fun i => (z i).n)
  generators : PermList Γ (fun i => (z i).gens.map (z i).v.act)
  image : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ a, (z (e a)).v.G, Scan.Table Δ (fun a => (z (e a)).v.act (g a)) →
      Scan.Table Δ (fun a => (z (e a)).ρ.toPerm (g a))

namespace Known

variable (h : Known Γ z)

include h

theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Known Δ (fun a => z (e a)) := by
  refine ⟨h.degree.weaken inc,h.positions.weaken inc,Word.weaken h.generators inc,?_⟩
  intro γ Θ f nxt
  exact h.image (e := e ∘ f) ⟨nxt.port ∘ inc.port,
    fun i a => (nxt.value _ a).trans (inc.value i _)⟩

theorem liftFin (m : α → ℕ) :
    Known (Γ.bindFin m) (fun a => z a.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem moves (a : ∀ i, Fin (z i).n) (ha : Num Γ (fun i => (a i).val)) :
    Atom.Probe.Computes Γ (fun i => (z i).v) (fun i g => ((z i).ρ.act (a i) g).val) := by
  intro β Δ e r hr g hg
  have image := h.image (e := e) (Δ := Δ) ⟨r,hr⟩ g hg
  have inv := image.inv (h.positions.pull e r hr)
  apply (inv.apply (j := fun j => a (e j)) (ha.pull e r hr)).congr
  intro j
  rw [← map_inv,RightAction.toPerm_apply,inv_inv]

theorem lifts (a : ∀ i, Fin (z i).n) (ha : Num Γ (fun i => (a i).val)) :
    PermList Γ (fun i => ((z i).lifts (a i)).map (z i).v.act) :=
  Atom.Probe.orbitOf (fun i => (z i).v) (fun i => (z i).gens)
    (X := fun i => Fin (z i).n) (fun i => (z i).ρ) a
    (fun i g => ((z i).ρ.act (a i) g).val) (fun _ _ _ => Fin.val_inj)
    h.degree (h.positions.congr fun _ => (Fintype.card_fin _).symm) h.generators (h.moves a ha)

theorem equal (a b : ∀ i, Fin (z i).n) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val)) :
    Num Γ (fun i => bit ((z i).labels (a i) = (z i).labels (b i))) := by
  let v := fun i => (z i).v
  let l := fun i => (z i).lifts (a i)
  let n := fun i => (l i).length
  have hs := h.lifts a ha
  have hn : Num Γ n := Atom.Probe.length v l hs
  have hm := h.moves a ha (Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
    (fun j => (l j.1).get j.2) (Atom.Probe.read v l h.degree hs)
  have test : Num (Γ.bindFin n) (fun j => bit
      (((z j.1).ρ.act (a j.1) ((l j.1).get j.2)).val = (b j.1).val)) := by
    apply (hm.iteEq (hb.liftFin n) (Num.const _ 1) (Num.const _ 0)).congr
    intro j
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  exact (witness hn (fun i j =>
    ((z i).ρ.act (a i) ((l i).get j)).val = (b i).val) test).congr
      fun i => congrArg bit (propext ((z i).same _ _).symm)

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Orbits
