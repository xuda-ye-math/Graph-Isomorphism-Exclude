module

public import GIReduce.Bound.Ordinary.Enlarge.Columns

@[expose] public section

/-!
# Minimal source for every nontrivial restoration coordinate

Choose a minimal projection kernel below the row being restored.
A perfect subgroup contained in every nontrivial normal subgroup
of that minimal row vanishes in the child. This includes genuine
diagonals as well as kernels lying strictly below the restored row.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

abbrev Source (i : Fin k) := x.P.original.Factor i

def Minimal (i : Fin k) : Prop :=
  ∀ j, x.P.original.rowKernel j ≤ x.P.original.rowKernel i →
    x.P.original.rowKernel j = x.P.original.rowKernel i

def Core (i : Fin k) (D : Subgroup (x.Source i)) : Prop :=
  Group.IsPerfect D ∧ ∀ N : Subgroup (x.Source i), N.Normal → N ≠ ⊥ → D ≤ N

theorem minimal_factor (a : x.grouped.active) (i : Fin k) (hi : x.labels.label i = a.val) :
    ∃ j, x.P.original.rowKernel j ≤ x.P.original.rowKernel i ∧ x.Minimal j ∧
      ∃ f : x.Source j →* x.grouped.Column (.inl a), Function.Surjective f ∧
        ∀ D : Subgroup (x.Source j), x.Core j D → D ≤ f.ker := by
  obtain ⟨j,hj,hm,f,hf,hk⟩ := x.P.minimal_factor x.labels
    (fun b c => (x.label_iff b c).mpr) i
  let e := x.groupedEquiv a i hi
  refine ⟨j,hj,hm,e.toMonoidHom.comp f,e.surjective.comp hf,?_⟩
  rintro D ⟨hp,hn⟩ g hg
  change e (f g) = 1
  rw [MonoidHom.mem_ker.mp (hk D hp hn hg),map_one]

theorem column_minimal (b : x.grouped.Slots) (ha : Nontrivial (x.grouped.Column b)) :
    ∃ j, x.Minimal j ∧
      ∃ f : x.Source j →* x.grouped.Column b, Function.Surjective f ∧
        ∀ D : Subgroup (x.Source j), x.Core j D → D ≤ f.ker := by
  cases b with
  | inr t => exact (not_nontrivial_iff_subsingleton.mpr (x.grouped.dummy t) ha).elim
  | inl t =>
    obtain ⟨i,hi⟩ := x.label_onto t
    obtain ⟨j,_,hj,hh⟩ := x.minimal_factor t i hi
    exact ⟨j,hj,hh⟩

variable (z : GeneratorCoset x.grouped.P.hull)

theorem frame_minimal (a : Fin (x.grouped.frame z).m)
    (ha : Nontrivial ((x.grouped.frame z).Part a)) :
    ∃ j, x.Minimal j ∧
      ∃ f : x.Source j →* (x.grouped.frame z).Part a, Function.Surjective f ∧
        ∀ D : Subgroup (x.Source j), x.Core j D → D ≤ f.ker :=
  x.column_minimal (x.grouped.numbering.symm a) ha

theorem all_perfect_simple
    (h : ∀ i, x.Minimal i → Subsingleton (x.Source i) ∨
      (IsSimpleGroup (x.Source i) ∧ Group.IsPerfect (x.Source i))) (a : Fin (x.grouped.frame z).m) :
    Subsingleton ((x.grouped.frame z).Part a) := by
  by_contra hn
  obtain ⟨j,hj,f,hf,hk⟩ := x.frame_minimal z a (not_subsingleton_iff_nontrivial.mp hn)
  apply hn
  rcases h j hj with hs | ⟨hs,hp⟩
  · exact hf.subsingleton
  have he : x.Core j ⊤ := by
    refine ⟨?_,fun N hN hne => (hN.eq_bot_or_eq_top.resolve_left hne).ge⟩
    let e := (Subgroup.topEquiv (G := x.Source j)).symm
    exact Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  have hz (y : (x.grouped.frame z).Part a) : y = 1 := by
    obtain ⟨g,rfl⟩ := hf y
    exact hk ⊤ he (Subgroup.mem_top g)
  exact ⟨fun u v => (hz u).trans (hz v).symm⟩

end GI.Faithful.Linked.Presented
