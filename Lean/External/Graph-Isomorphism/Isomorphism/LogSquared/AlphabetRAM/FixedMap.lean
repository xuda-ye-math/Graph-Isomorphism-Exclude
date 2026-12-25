module

public import Isomorphism.LogSquared.AlphabetRAM.FixedDegree

@[expose] public section

/-! # Natural-letter bijections at the two remaining constant degrees -/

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


namespace Fixed
open GI.LogSquared.Alphabet.Elements

variable {j : ℕ} (hj : 7 ≤ j)

def atDegree (hj : 7 ≤ j) (u : matchesAlt c j) : NaturalModel c.denote :=
  naturalModel (book c (count c u)) hj ((criterion c (count c u)).mpr u)

variable {c} {d : Cover (Fin k)}

theorem across (a : Arrow c d) (s : matchesAlt c j) : matchesAlt d j :=
  ⟨a.iso.symm.trans s.some⟩

def move (hj : 7 ≤ j) (a : Arrow c d) (s : matchesAlt c j) : Fin j ≃ Fin j :=
  (atDegree c hj s).induced (atDegree d hj (across a s)) a.iso

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}

theorem put (a : ∀ i, Arrow (u i) (v i))
    (h : Word Γ (fun i => (a i).F.input)) (s : ∀ i, matchesAlt (u i) j) :
    Word Γ (fun i => table (move hj (a i) (s i))) := by
  have p := Morphism.parse (fun i => (a i).F) h
  let l := fun i => count (u i) (s i)
  let r := fun i => count (v i) (across (a i) (s i))
  apply output (join (products l p.source) (join (products r p.target) (mapping l r a h)))
  intro i k he
  obtain ⟨he,hf,hg⟩ := (show _ ∧ _ ∧ _ from
    ⟨(Prod.mk.inj he).1,(Prod.mk.inj (Prod.mk.inj he).2).1,(Prod.mk.inj (Prod.mk.inj he).2).2⟩)
  apply congrArg table
  exact consistent _ _ _ _ _ _ hj
    ((criterion (u i) (l i)).mpr (s i)) ((criterion (v i) (r i)).mpr (across (a i) (s i)))
    ((criterion (u k) (l k)).mpr (s k)) ((criterion (v k) (r k)).mpr (across (a k) (s k)))
    he hf hg

structure Question (j : ℕ) where
  m : ℕ
  k : ℕ
  c : Cover (Fin m)
  d : Cover (Fin k)
  a : Arrow c d
  s : matchesAlt c j

theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m k : ℕ) (c : Cover (Fin m)) (d : Cover (Fin k))
      (a : Arrow c d) (s : matchesAlt c j),
      j ≤ m ∧ (move hj a s).altCongrHom =
          ((atDegree c hj s).ident.symm.trans a.iso).trans (atDegree d hj (across a s)).ident ∧
      RunsIn p a.F.input (table (move hj a s)) ((a.F.input.length+2)^b) := by
  have claim : CoreRAM.Polynomial (fun x : Question j => x.a.F.input)
      (fun x => table (move hj x.a x.s)) := by
    apply CoreRAM.polynomial
    intro α Γ e h
    exact put hj (fun i => (e i).a) h (fun i => (e i).s)
  obtain ⟨p,b,go⟩ := claim
  refine ⟨p,b,fun m k c d a s => ⟨?_,NaturalModel.induced_eq _ _ _,go ⟨m,k,c,d,a,s⟩⟩⟩
  have := alternatingGroup.isSimpleGroup (show 5 ≤ Nat.card (Fin j) by rw [Nat.card_fin]; omega)
  let : IsSimpleGroup c.denote := s.some.isSimpleGroup
  exact GI.Simple.alt_degree_le ((by decide : 3 ≤ 7).trans hj) s.some (embeds c)

end Fixed

end GI.LogSquared.Alphabet
end
