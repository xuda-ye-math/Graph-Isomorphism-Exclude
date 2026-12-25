module

public import Isomorphism.LogSquared.InnerRAM.Signal

@[expose] public section

/-! # Size and meaning of the faithful permutation chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



variable {m : ℕ} (c : Cover (Fin m)) [Nontrivial c.denote]

abbrev v := Morphism.view c

def E : GI.Service.Exposure c.project (Fintype.card (Fin m)) := (v c).D.expose c.generators c.generated c.project c.project_surjective
  c.relations (c.denominator_generated.trans c.ker_project.symm)

abbrev w := View.ofDomain (E c).domain
instance nonemptyView : Nontrivial (w c).G := (E c).nontrivial

abbrev word := packet (w c) (E c).gens

theorem degree : (w c).n ≤ m := by
  exact (E c).degree.trans (Fintype.card_fin m).le

theorem count : (E c).gens.length ≤ m^2 :=
  (E c).length.trans (Nat.pow_le_pow_left (Fintype.card_fin m).le _)

theorem length : (word c).length ≤ (m+2)^6 := by
  let n := m+2
  have h : 2 ≤ n := Nat.le_add_left _ _
  have hn : (w c).n + 1 ≤ n := by have := degree c; unfold n; omega
  have hs : ((E c).gens.map (w c).act).length ≤ n^2 := by
    erw [List.length_map]
    exact (count c).trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)
  unfold word packet
  rw [List.length_append,Codec.nat_length]
  exact Size.plus h (Size.one hn) (Size.list _ _ h hs (by decide : 1 ≤ 2)
    (fun g _ => Size.permutation hn g))

theorem detect (q : Query) (d : ℕ) :
    ¬(v c).act ((E c).lift (marker q (w c) (E c).gens (E c).generated d)) ∈
      listGroup (c.relations.map (v c).act) ↔ q.read (word c) d := by
  have mem (x : c.group) : x ∈ c.denominator ↔ c.project x = 1 := by
    rw [← MonoidHom.mem_ker,c.ker_project]
  erw [listGroup_map,Subgroup.mem_map_iff_mem (v c).faithful,c.denominator_generated,mem]
  obtain ⟨f,inj,_,lift⟩ := (E c).correct
  have zero (a : (E c).A) : f a = 1 ↔ a = 1 :=
    ⟨fun h => inj (h.trans (map_one f).symm),fun h => h.symm ▸ map_one f⟩
  erw [lift,zero]
  exact marks q (w c) (E c).gens (E c).generated d

end GI.LogSquared.InnerRAM
end
