module

public import GIE.Nested.Lookup

@[expose] public section

/-! # Reading the group once and evaluating both of its actions -/

noncomputable section
namespace GIE.Nested

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u c : ℕ}

open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Context α} {q : α → Request} {y : α → Live}

structure Visible (Γ : Context α) (q : α → Request) : Prop where
  group : Present Γ (fun i => (q i).D)
  size : Num Γ (fun i => (q i).u)
  marks : Num Γ (fun i => (q i).c)
  letters : PermList Γ (fun i => (q i).D.gens.map (q i).ρ)
  markers : PermList Γ (fun i => (q i).D.gens.map (q i).μ)
  left : Given Γ (fun i => (q i).X)
  right : Given Γ (fun i => (q i).Y)

theorem visible (w : Word Γ (fun i => (q i).input)) : Visible Γ q := by
  obtain ⟨ht,y⟩ := readNat w
  obtain ⟨hv,y⟩ := readNat y
  obtain ⟨hu,y⟩ := readNat y
  obtain ⟨hc,y⟩ := readNat y
  obtain ⟨hd,y⟩ := readPair y
  obtain ⟨hp,y⟩ := readPair y
  obtain ⟨hm,y⟩ := readPair y
  obtain ⟨ha,hb⟩ := readPair y
  exact ⟨⟨ht,hv,hd⟩,hu,hc,hp,hm,ha,hb⟩

theorem Visible.write (h : Visible Γ q) : Word Γ (fun i => (q i).input) :=
  h.group.param.put.append (h.group.degree.put.append (h.size.put.append (h.marks.put.append
    (writePair h.group.perms (writePair h.letters (writePair h.markers (writePair h.left h.right)))))))

theorem Visible.liftFin (h : Visible Γ q) (m : α → ℕ) :
    Visible (Γ.bindFin m) (fun z => q z.1) := visible (h.write.liftFin m)

theorem Visible.first (h : Visible Γ q) : Word Γ (fun i => (q i).first.input) :=
  Subsets.Read.write (x := fun i => (q i).first)
    ⟨h.group,h.size,h.letters,union_word h.left,union_word h.right⟩

theorem Visible.evaluate (h : Visible Γ q) (a : ∀ i, (q i).G)
    (hw : Scan.Table Γ (fun i => (q i).D.embedding (a i))) :
    Scan.Table Γ (fun i => (q i).ρ (a i)) ∧ Scan.Table Γ (fun i => (q i).μ (a i)) :=
  ⟨second_table (ρ := fun i => (q i).ρ) h.group h.size h.letters a hw,
   second_table (ρ := fun i => (q i).μ) h.group h.marks h.markers a hw⟩

structure Active (Γ : Context α) (y : α → Live) : Prop where
  original : Visible Γ (fun i => (y i).q)
  restricted : Present Γ (fun i => (y i).data)
  rep : Scan.Table Γ (fun i => (y i).q.D.embedding (y i).z.rep)

theorem active (w : Word Γ (fun i => (y i).input)) : Active Γ y := by
  obtain ⟨b,c⟩ := readPair w
  have h := visible (q := fun i => (y i).q) b
  obtain ⟨m,r⟩ := Solvable.parts (fun i => (y i).q.D.embedding) (fun i => some (y i).z)
    h.group.degree c
  refine ⟨h,⟨h.group.param,h.group.degree,?_⟩,r⟩
  exact Word.congr m fun i => congrArg (Codec.permutation _).list.put
    ((y i).q.D.restrict_images _).symm

end GIE.Nested
