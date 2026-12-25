module

public import Isomorphism.LogSquared.AlphabetRAM.Bijection
public import Isomorphism.Quartic.Affine.Recognize.Candidates
public import Isomorphism.LogSquared.QuotientRAM.GroupProgram

@[expose] public section

/-! # Detecting the alternating case and constructing a chart without advice -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


variable {α β : Type} {Γ : Context α} {Δ : Context β} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}

open Morphism

theorem detect [∀ i, IsSimpleGroup (u i).denote] [∀ i, Group.IsPerfect (u i).denote]
    (h : Explicit.Wire.Given Γ u) :
    Num Γ (fun i => bit (large (u i).denote)) := by
  exact Wide.Wire.CoordinatePlay.largeTest (fun i => Morphism.view (u i))
    (fun i => (u i).generators) (fun i => (u i).generated) (fun i => (u i).project)
    (fun i => (u i).project_surjective) (fun i => (u i).relations)
    (fun i => (u i).denominator_generated.trans (u i).ker_project.symm) h.degree
    (Morphism.tables (fun i => (u i).generators) h.gens)
    (Morphism.tables (fun i => (u i).relations) h.relations)

theorem shortened (s : ∀ i, List (u i).group) (a : ∀ i, large (u i).denote)
    (hn : Num Γ n) (hs : PermList Γ (fun i => (s i).map (u i).group.subtype)) :
    PermList Γ (fun i => ((base (u i)).reduce (s i)).map (chart (u i) (a i)).act) := by
  apply Word.congr (hs.compressed hn)
  intro i
  simp only [act_eq]
  exact congrArg (Codec.permutation (n i)).list.put
    (Atom.Grow.reduce_map (base (u i)) (u i).group.subtype
      (u i).group.subtype_injective (s i)).symm

theorem ready (h : Explicit.Wire.Given Γ u) (a : ∀ i, large (u i).denote) :
    Letters.Ready Γ (fun i => chart (u i) (a i)) := by
  refine Letters.ready Locate.candidatesComputer _ (fun _ => rfl) (fun _ => rfl)
    h.degree h.degree ?_ ?_
  · exact shortened (fun i => (u i).generators) a h.degree h.gens
  · exact shortened (fun i => (u i).relations) a h.degree h.relations

end GI.LogSquared.Alphabet
end
