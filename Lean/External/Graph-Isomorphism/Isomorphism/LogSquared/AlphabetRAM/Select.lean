module

public import Isomorphism.LogSquared.AlphabetRAM.Choose

@[expose] public section

/-! # Uniform selection between natural and element letters -/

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


open GI.Simple Fixed
namespace Seven

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}

theorem either {f g : α → Prop} (h : Num Γ (fun i => bit (f i)))
    (k : Num Γ (fun i => bit (g i))) : Num Γ (fun i => bit (f i ∨ g i)) := by
  apply (bit_not (bit_and (bit_not h) (bit_not k))).congr
  intro i
  exact congrArg bit (propext (by tauto))

theorem flag [∀ i, IsSimpleGroup (u i).denote] [∀ i, Group.IsPerfect (u i).denote]
    (x : Explicit.Wire.Given Γ u) :
    Num Γ (fun i => bit (NaturalAlternating (u i).denote)) := by
  apply (either (detect x) (either (test_fixed x 7) (test_fixed x 8))).congr
  intro i
  exact congrArg bit (propext (alternatives _).symm)

theorem selector :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m))
      [IsSimpleGroup c.denote] [Group.IsPerfect c.denote],
      RunsIn p (QuotientChief.input c) (Codec.nat.put (bit (NaturalAlternating c.denote)))
        (((QuotientChief.input c).length+2)^b) := by
  have claim : CoreRAM.Polynomial (fun x : SimpleSection => QuotientChief.input x.c)
      (fun x => Codec.nat.put (bit (NaturalAlternating x.c.denote))) := by
    apply CoreRAM.polynomial
    intro α Γ e h
    let : ∀ i, IsSimpleGroup (e i).c.denote := fun i => (e i).simple
    let : ∀ i, Group.IsPerfect (e i).c.denote := fun i => (e i).perfect
    exact (flag (QuotientChief.read (z := fun i => (e i).c) h)).put
  obtain ⟨p,b,go⟩ := claim
  exact ⟨p,b,fun m c s t => go ⟨m,c,s,t⟩⟩

variable (a : ∀ i, Arrow (u i) (v i))
    (h : Word Γ (fun i => (a i).F.input))
    (s : ∀ i, NaturalAlternating (u i).denote)

include h in
theorem tinyTable (hs : ∀ i, ¬ large (u i).denote) :
    Word Γ (fun i => table (transport (a i) (s i))) := by
  have p := Morphism.parse (fun i => (a i).F) h
  let P := fun i => matchesAlt (u i) 7
  apply cases_word (test_fixed p.source 7)
  · let f := @Subtype.val α P
    have claim := Fixed.put (j := 7) (Γ := Γ.reindex f)
      (u := fun i => u (f i)) (v := fun i => v (f i))
      le_rfl (fun i => a (f i)) (h.reindex f) (fun i => i.2)
    exact claim.congr (fun i => (seven_eq (a (f i)) (s (f i)) (hs (f i)) i.2).symm)
  let f := @Subtype.val α (fun i => ¬ P i)
  have claim := Fixed.put (j := 8) (Γ := Γ.reindex f)
    (u := fun i => u (f i)) (v := fun i => v (f i))
    (by decide) (fun i => a (f i)) (h.reindex f)
    (fun i => eight (u (f i)) (s (f i)) (hs (f i)) i.2)
  exact claim.congr (fun i => (eight_eq (a (f i)) (s (f i)) (hs (f i)) i.2).symm)

include h in
theorem fullTable [∀ i, IsSimpleGroup (u i).denote] [∀ i, Group.IsPerfect (u i).denote] :
    Word Γ (fun i => table (transport (a i) (s i))) := by
  have p := Morphism.parse (fun i => (a i).F) h
  let P := fun i => large (u i).denote
  apply cases_word (detect p.source)
  · let f := @Subtype.val α P
    have claim := putTable (Γ := Γ.reindex f)
      (u := fun i => u (f i)) (v := fun i => v (f i))
      (fun i => a (f i)) (h.reindex f) (fun i => i.2)
    exact claim.congr (fun i => (large_eq (a (f i)) (s (f i)) i.2).symm)
  let f := @Subtype.val α (fun i => ¬ P i)
  exact tinyTable (Γ := Γ.reindex f)
    (u := fun i => u (f i)) (v := fun i => v (f i))
    (fun i => a (f i)) (h.reindex f) (fun i => s (f i)) (fun i => i.2)

end Seven

end GI.LogSquared.Alphabet
end
