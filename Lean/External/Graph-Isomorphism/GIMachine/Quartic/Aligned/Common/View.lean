module

public import GIMachine.Quartic.Aligned.Common.Input
public import GIMachine.First.Factor.Pairs
public import GIMachine.First.Image.Membership

@[expose] public section

/-!
# Extracting the two visible columns and testing the top

The source action is the disjoint sum of its top and original marked
actions. Testing surjectivity needs just one subgroup inclusion of
permutation lists, computed by the existing ordered compressor.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First First.Image GI.Faithful GI.Faithful.Linked.CommonData

noncomputable def columns (J : Job) : J.H →* Factor.Column J.s J.n :=
  (J.topView.comp J.top).prod J.points

theorem view_eq (J : Job) (g : J.H) :
    J.view g = Factor.encodeColumn J.s J.n (columns J g) := by
  let z := columns J g
  change finSumFinEquiv.permCongr (Equiv.Perm.sumCongr z.1 z.2) =
    Factor.encodeColumn J.s J.n z
  apply Equiv.ext
  intro i
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective i
  cases y with
  | inl p =>
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    exact (Factor.left z p).symm
  | inr p =>
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    exact (Factor.right z p).symm

noncomputable def tops (J : Job) (l : List J.H) := l.map (J.topView.comp J.top)

theorem projected_iff {G Q : Type} [Group G] [Group Q] {d m n : ℕ}
    (M : Numbered d m G) (N : Numbered d n Q) (p : G →* Q) (hp : Function.Surjective p)
    (l : List G) :
    listGroup (M.gens.map (N.action.comp p)) ≤ listGroup (l.map (N.action.comp p)) ↔
      Function.Surjective (p.comp (listGroup l).subtype) := by
  rw [listGroup_map,listGroup_map,← Subgroup.map_map,← Subgroup.map_map,
    Subgroup.map_le_map_iff_of_injective N.injective,M.generated,
    Subgroup.map_top_of_surjective _ hp,top_le_iff,
    ← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range]

theorem included_iff (J : Job) (l : List J.H) :
    listGroup (tops J J.C.host.gens) ≤ listGroup (tops J l) ↔
      Function.Surjective (J.top.comp (listGroup l).subtype) :=
  projected_iff J.C.host J.C.numbered J.top J.C.projection.onto l

variable {α : Type} {Γ : Context α} (z : α → Job)

theorem unpack {g : ∀ a, (z a).H} (hs : Num Γ (fun a => (z a).s))
    (hn : Num Γ (fun a => (z a).n)) (hg : Scan.Table Γ (fun a => (z a).view (g a))) :
    Scan.Record Γ (fun a => columns (z a) (g a)) :=
  Factor.unpack hs hn (Word.congr hg (fun a => congrArg (Codec.permutation _).put
    (view_eq (z a) (g a))))

theorem tops_word (l : ∀ a, List (z a).H) (hs : Num Γ (fun a => (z a).s))
    (hn : Num Γ (fun a => (z a).n))
    (hl : PermList Γ (fun a => (l a).map (z a).view)) :
    PermList Γ (fun a => tops (z a) (l a)) := by
  let k := fun a => (l a).length
  have count := Atom.Probe.count (l := l) (f := fun a => (z a).view) hl
  have each := Atom.Probe.entries (l := l) (f := fun a => (z a).view) hl (hs.add hn)
  apply Atom.Probe.mapTables (l := l) (fun a => (z a).topView.comp (z a).top) count
  exact (unpack (fun b : Σ a, Fin (k a) => z b.1)
    (g := fun b => (l b.1).get b.2) (hs.liftFin k) (hn.liftFin k) each).left

namespace Data

variable {z} (h : Data Γ z)

include h

theorem full (l : ∀ a, List (z a).H) (hl : PermList Γ (fun a => (l a).map (z a).view)) :
    Num Γ (fun a => Image.bit (Function.Surjective ((z a).top.comp (listGroup (l a)).subtype))) :=
  ((tops_word z (fun a => (z a).C.host.gens) h.s h.n h.source).included
    (tops_word z l h.s h.n hl) h.s).congr
      fun a => congrArg Image.bit (propext (included_iff (z a) (l a)))

theorem first_pass : Num Γ (fun a => Image.bit (z a).First) :=
  h.full (fun a => (z a).U.generators) h.first

theorem second_pass : Num Γ (fun a => Image.bit (z a).Second) :=
  h.full (fun a => (z a).V.generators) h.second

end Data
end GI.RAM.Quartic.Aligned.Common
