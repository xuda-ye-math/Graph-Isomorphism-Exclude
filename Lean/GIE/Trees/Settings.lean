module

public import GIE.Trees.Pass

@[expose] public section

/-! # The threshold, boundary width and tuple count are separate machine inputs -/

noncomputable section
namespace GIE.Trees

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

structure Settings where
  b : ℕ
  t : ℕ
  k : ℕ
  bound : 5 ≤ t
  fits : b ≤ t

namespace Settings

def word (p : Settings) (n : ℕ) :=
  Codec.nat.put p.b ++ (Codec.nat.put p.t ++ (Codec.nat.put p.k ++ Codec.nat.put (Anchors.span n p.k)))

structure Known (Γ : Context α) (n : α → ℕ) (p : α → Settings) : Prop where
  width : Num Γ (fun i => (p i).b)
  degree : Num Γ (fun i => (p i).t)
  length : Num Γ (fun i => (p i).k)
  cap : Num Γ (fun i => Anchors.span (n i) (p i).k)

variable {p : α → Settings}

theorem read (w : Word Γ (fun i => (p i).word (n i))) : Known Γ n p := by
  obtain ⟨b,w⟩ := readNat w
  obtain ⟨t,w⟩ := readNat w
  obtain ⟨k,v⟩ := readNat w
  exact ⟨b,t,k,v.headField.congr fun _ => by simpa using field_zero _ []⟩

theorem Known.write (h : Known Γ n p) : Word Γ (fun i => (p i).word (n i)) :=
  h.width.put.append (h.degree.put.append (h.length.put.append h.cap.put))

theorem Known.lift (h : Known Γ n p) (m : α → ℕ) :
    Known (Γ.bindFin m) (fun z => n z.1) (fun z => p z.1) :=
  ⟨h.width.liftFin m,h.degree.liftFin m,h.length.liftFin m,h.cap.liftFin m⟩

theorem zero (Γ : Context α) (n : α → ℕ) :
    Num Γ (fun i => Anchors.span (n i) 0) :=
  (Num.const Γ 1).congr fun _ => (pow_zero _).symm

end Settings

end GIE.Trees
