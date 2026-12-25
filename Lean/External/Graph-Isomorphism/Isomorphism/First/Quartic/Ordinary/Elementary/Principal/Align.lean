module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Action
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Choosing the actual aligning permutation

The sparse comparison first forms a transversal of the orbit of its
source label. The first successful representative in that ordered list,
including repeated generator images, is the alignment used by the query.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Types

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G) [(listGroup s).Normal]
    (hs : N.action.Simple) (hn : 0 < N.dimension) (a b : Labels N s)

def seeks (g : N.G) : Bool := by
  let _ := labelEq N s
  exact decide ((labelsAction N s).act a g = b)

theorem seeks_iff (g : N.G) : seeks N s a b g = true ↔ (labelsAction N s).act a g = b := by
  let _ := labelEq N s
  rw [seeks,decide_eq_true_eq]

theorem finds_alignment :
    (candidates N s hs hn a).find? (seeks N s a b) = some (align N s hs hn a b) := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  let r := (candidates N s hs hn a).find? (seeks N s a b)
  change r = some (r.getD 1)
  have h : r ≠ none := by
    intro he
    obtain ⟨g,hg⟩ := GI.Abelian.Types.transitive (listGroup s) hs a b
    obtain ⟨u,hu,hu'⟩ := Sift.orbitReps_complete (labelsAction N s) a N.gens
      (show g ∈ listGroup N.gens by rw [N.generated]; exact Subgroup.mem_top _)
    exact List.find?_eq_none.mp he u hu ((seeks_iff N s a b u).mpr (hu'.trans hg))
  cases he : r with
  | none => exact (h he).elim
  | some => rfl

end GI.Vector.Affine.Frame.Types

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open GI.Vector.Affine.Frame.Types GI.Abelian.Types
open scoped IsMulCommutative

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a))

variable (s : ∀ i, List (M i).G) [∀ i, (listGroup (s i)).Normal]
    (hs : ∀ i, (M i).action.Simple) (hn : ∀ i, 0 < (M i).dimension)
    (hc : Num Γ (fun i => (roster (M i) (s i) (hs i) (hn i)).length))
    (a : ∀ i, Labels (M i) (s i))
    (ha : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests (a i).val.val))

include h v hc ha

theorem typeCandidates :
    PermList Γ (fun i => (candidates (M i) (s i) (hs i) (hn i) (a i)).map (u i)) := by
  let _ : ∀ i, DecidableEq (Labels (M i) (s i)) := fun i => labelEq (M i) (s i)
  let _ : ∀ i, Fintype (Labels (M i) (s i)) :=
    fun i => labelType (M i) (s i) (hs i) (hn i)
  have nc : Num Γ (fun i => Fintype.card (Labels (M i) (s i))) :=
    hc.congr fun i => (GI.Vector.Affine.Frame.Types.count (M i) (s i) (hs i) (hn i)).symm.trans
      Nat.card_eq_fintype_card
  exact (QuarticProjection.Cyclic.transversal (ρ := fun i => labelsAction (M i) (s i))
    (x := a) (u := u) (fun i => (M i).gens) h.degree nc
    (Principal.LabelStep.check h v (fun i => normalized (M i).action (listGroup (s i))) a ha)
    h.perms).1

theorem typeAlign (b : ∀ i, Labels (M i) (s i))
    (hb : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests (b i).val.val)) :
    Scan.Table Γ (fun i => u i (align (M i) (s i) (hs i) (hn i) (a i) (b i))) := by
  let l := fun i => candidates (M i) (s i) (hs i) (hn i) (a i)
  let k := fun i => (l i).length
  let q := fun i => seeks (M i) (s i) (a i) (b i)
  have hl := h.typeCandidates v s hs hn hc a ha
  have hk := Atom.Probe.count (l := l) (f := fun i => u i) hl
  have he := Atom.Probe.entries (l := l) (f := fun i => u i) hl h.degree
  have hp : Num (Γ.bindFin k) (fun z => bit (q z.1 ((l z.1).get z.2) = true)) := by
    apply ((h.liftFin k).hitsLabel (fun z => v z.1) (fun z => s z.1)
      (fun z => a z.1) (fun z => b z.1) (ha.liftFin k) (hb.liftFin k)
      (fun z => (l z.1).get z.2) he).congr
    exact fun z => congrArg bit (propext (seeks_iff _ _ _ _ _).symm)
  obtain ⟨j,hj,eq⟩ := Image.find_some (l := l) (q := q) hk hp (fun i =>
    finds_alignment (M i) (s i) (hs i) (hn i) (a i) (b i))
  apply Word.congr (Atom.Probe.get (l := l) (f := fun i => u i) hl h.degree (i := j) hj)
  intro i
  exact congrArg (fun g => (Codec.permutation _).put (u i g)) (eq i)

end GI.RAM.First.Quartic.Inflation.Affine.Data
