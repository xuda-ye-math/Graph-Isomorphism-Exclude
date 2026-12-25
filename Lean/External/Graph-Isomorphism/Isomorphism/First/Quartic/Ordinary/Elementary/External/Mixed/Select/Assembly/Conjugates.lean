module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Bases
public import GIMachine.Quartic.Solvable.Selection.Cosets

@[expose] public section

/-!
# Equality of conjugate subgroups and of right cosets

A label is represented by a conjugator. Two labels coincide if and
only if their generator lists generate the same subgroup. For the
coset labels used in the inner traversal one membership test suffices.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

open Selection (Flag)

theorem coset_matches {α : Type} {Γ : Formula.Context α}
    {S : α → Type} [∀ i, Group (S i)] {n : α → ℕ}
    (u : ∀ i, S i →* Perm (n i)) (hu : ∀ i, Function.Injective (u i))
    (l : ∀ i, List (S i)) (hn : Num Γ n)
    (hl : PermList Γ (fun i => (l i).map (u i))) :
    Seed.Matches Γ (fun i => cosets (listGroup (l i))) (fun _ => QuotientGroup.mk 1) u := by
  intro β Δ e r he g h hg hh
  have hn' := hn.pull (Δ := Δ) e r he
  have hs : PermList Δ (fun z => (l (e z)).map (u (e z))) := Word.pull hl e r he
  apply (hs.member (hg.mul (hh.inv hn') hn') hn').congr
  intro z
  simp only [cosets_iff,← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem (hu _)]

namespace Pass

variable (x : Pass) (A : Subgroup x.J) (l : List x.J)

def conjugates (g : x.H) :=
  l.map (MulAut.conjNormal (H := x.J) g⁻¹).toMonoidHom

theorem maps (g : x.H) :
    (x.conjugates l g).map x.jact =
      (l.map x.jact).map fun y => (x.u g)⁻¹ * y * ((x.u g)⁻¹)⁻¹ := by
  rw [conjugates,List.map_map,List.map_map]
  refine List.map_congr_left fun a _ => ?_
  change x.u (g⁻¹ * a.val * (g⁻¹)⁻¹) = _
  simp only [Function.comp_apply,map_mul,map_inv,jact,MonoidHom.comp_apply,Subgroup.subtype_apply]

theorem coincide (hl : listGroup l = A) (g h : x.H) :
    Selection.Flag.atConjugate A g = Selection.Flag.atConjugate A h ↔
      listGroup ((x.conjugates l g).map x.jact) = listGroup ((x.conjugates l h).map x.jact) := by
  rw [Selection.Flag.at_eq,listGroup_map,listGroup_map,
    (Subgroup.map_injective x.injective_j).eq_iff,conjugates,conjugates,
    listGroup_map,listGroup_map,hl]
  rfl

end Pass

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}
    {D : ∀ i, (x i).Supply}

theorem conjugate_matches (A : ∀ i, Subgroup (x i).J) (l : ∀ i, List (x i).J)
    (hle : ∀ i, listGroup (l i) = A i)
    (hn : Num Γ (fun i => (x i).a.n))
    (hl : PermList Γ (fun i => (l i).map (x i).jact)) :
    Seed.Matches Γ (fun i => Selection.Flag.move (A i)) (fun _ => QuotientGroup.mk 1)
      (fun i => (x i).u) := by
  intro β Δ e r he g h hg hh
  have hn' := hn.pull (Δ := Δ) e r he
  have hs : PermList Δ (fun z => (l (e z)).map (x (e z)).jact) := Word.pull hl e r he
  have hs' (t : ∀ z, (x (e z)).H) (ht : Scan.Table Δ (fun z => (x (e z)).u (t z))) :
      PermList Δ (fun z => ((x (e z)).conjugates (l (e z)) (t z)).map (x (e z)).jact) := by
    apply Word.congr (hs.conjugates (ht.inv hn') hn')
    intro z
    exact congrArg (Codec.permutation _).list.put ((x (e z)).maps _ _).symm
  have hl := hs' g hg
  have hr := hs' h hh
  apply (bit_and (hl.included hr hn') (hr.included hl hn')).congr
  intro z
  exact congrArg bit (propext <| le_antisymm_iff.symm.trans
    ((x (e z)).coincide _ _ (hle _) _ _).symm)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

