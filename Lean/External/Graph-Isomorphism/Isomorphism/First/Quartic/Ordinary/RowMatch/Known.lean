module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Grid
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Incidence
public import Isomorphism.First.Quartic.Ordinary.RowLayer.Images
public import GIReduce.Bound.Ordinary.Table.Local.Matching
public import GIMachine.Quartic.Affine.TopOnly.Columns

@[expose] public section

/-!
# The visible data of a binary matching problem

The generating list need only generate the subgroup of the
given coset. Keeping its order allows us to pass between
kernel elements, top permutations and point permutations.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus.Match

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.RAM.ShortRead

variable {α : Type} {Γ : Context α} {d m s n : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)]
    {x : ∀ a, Matching.Problem (d a) (m a) (s a) (n a) (G a)}

structure Known (Γ : Context α)
    (x : ∀ a, Matching.Problem (d a) (m a) (s a) (n a) (G a)) : Prop where
  degree : Num Γ m
  topDegree : Num Γ s
  points : Num Γ n
  cover : PermList Γ (fun a => (x a).coset.generators.map (x a).cover)
  top : PermList Γ (fun a => (x a).coset.generators.map (x a).top)
  action : PermList Γ (fun a => (x a).coset.generators.map (x a).action.toPerm)
  offset : Scan.Table Γ (fun a => (x a).cover (x a).coset.rep)
  topOffset : Scan.Table Γ (fun a => (x a).top (x a).coset.rep)
  source : Word Γ (fun a => List.ofFn (x a).source)
  shifted : Word Γ (fun a => List.ofFn (x a).shifted)

namespace Known

variable (h : Known Γ x)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i a, Δ.val (r i) a = Γ.val i (e a)) :
    Known Δ (fun a => x (e a)) :=
  ⟨h.degree.pull e r he,h.topDegree.pull e r he,h.points.pull e r he,Word.pull h.cover e r he,
    Word.pull h.top e r he,Word.pull h.action e r he,Word.pull h.offset e r he,
    Word.pull h.topOffset e r he,h.source.pull e r he,h.shifted.pull e r he⟩

theorem liftFin (l : α → ℕ) : Known (Γ.bindFin l) (fun a => x a.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem topGens : PermList Γ (fun a => (x a).numbered.gens.map (x a).numbered.action) := by
  apply Word.congr h.top
  intro a
  apply congrArg (Codec.permutation _).list.put
  exact (Service.liftList_map (x a).Q _ (listGroup_map _ _).le).symm

theorem kernel : PermList Γ (fun a => (x a).lift.kernel.map (x a).cover) :=
  Affine.TopOnly.Columns.kernel (fun a => (x a).cover) (fun _ => MonoidHom.id _)
    (fun a => (x a).top) (fun a => (x a).coset.generators)
    h.degree h.topDegree h.cover h.top

theorem acting (g : ∀ a, (x a).L) (hg : Scan.Table Γ (fun a => (x a).cover (g a).val)) :
    Scan.Table Γ (fun a => (x a).restricted.toPerm (g a)) := by
  let l := fun a => [(g a).val]
  have hin : ∀ a, ∀ u ∈ l a, u ∈ listGroup (x a).coset.generators := by
    intro a u hu
    exact (List.mem_singleton.mp hu).symm ▸ (g a).property
  have hs := Atom.Lift.transfer_on (fun a => (x a).cover) (fun a => (x a).action.toPerm)
    (fun a => (x a).coset.generators) l
    (fun a _ _ _ _ e => congrArg (x a).action.toPerm ((x a).faithful e)) hin
    h.degree h.points h.cover h.action ((PermList.empty m).cons hg)
  apply Word.congr (hs.get h.points (i := fun _ => ⟨0,Nat.zero_lt_succ _⟩) (Num.const _ 0))
  intro a
  apply congrArg (Codec.permutation _).put
  ext y
  simp [l,Matching.Problem.restricted,RightAction.comap,RightAction.toPerm_apply]

end Known

end GI.RAM.Quartic.Focus.Match

