module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Outer
public import GIReduce.Abelian.Preliminary.Cover.Run

@[expose] public section

/-!
# A visible test for trivial row groups

Every row is trivial exactly when the top kernel is contained in the
invisible subgroup. A single failed sift suffices to infer that every
row in a uniform chart is nontrivial.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H]
    {n : ℕ} (C : Chart H Q I n)

def blank : Bool := contained C.view C.roots C.invisible

variable {C} {K : I → Type} [∀ i, Group (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    (h : C.Valid q π e)

include h

theorem Valid.blank_iff : C.blank = true ↔ ∀ i, Subsingleton (K i) := by
  classical
  rw [blank,contained_iff,C.generated,h.denominator]
  constructor
  · intro hle i
    have one (g : K i) : g = 1 := by
      obtain ⟨x,rfl⟩ := h.entry_onto i g
      have ht : Direct.toKernel q π C.top h.top x = 1 :=
        Subtype.ext (MonoidHom.mem_ker.mp (hle x.property))
      change e (Direct.toKernel q π C.top h.top x) i = 1
      rw [ht,map_one]
      rfl
    exact ⟨fun x y => (one x).trans (one y).symm⟩
  intro hs x hx
  have he : Direct.toKernel q π C.top h.top ⟨x,hx⟩ = 1 :=
    e.injective (funext fun i => (hs i).elim _ _)
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val he)

theorem Valid.present (hn : C.blank ≠ true) (equiv : ∀ i j, Nonempty (K i ≃* K j)) :
    ∀ i, Nontrivial (K i) := by
  intro i
  rcases subsingleton_or_nontrivial (K i) with hs|hs
  · exact False.elim (hn (h.blank_iff.mpr fun j =>
      (equiv j i).some.injective.subsingleton))
  exact hs

variable [Fintype I] [DecidableEq I] [∀ i, Finite (K i)] {v : I → ℕ}

theorem Valid.inexpensive (main : GI.CFSG.Factors)
    (adm : ∀ i, Admissible (K i) (v i)) (hn : C.selected ≠ true) :
    Cheap K v :=
  cap GI.CFSG.Scale.outer_window (small_ledger main.outer_order adm
    (fun i hi => hn (h.selected_iff.mpr ⟨i,hi⟩)))

end GI.Abelian.Preliminary.Cover.Chart
