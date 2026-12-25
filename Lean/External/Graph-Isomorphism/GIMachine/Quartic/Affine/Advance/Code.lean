module

public import GIMachine.Quartic.Affine.Principal.Layer
public import GIReduce.Vector.Affine.Principal.Packing

@[expose] public section

/-!
# Numbered packets for the centralizer chain

The quotient rows are ordered by the ambient generating list. The
letter rows are ordered by the chosen subgroup generators. These lists
are distinct even when both permutation domains have the same size.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

section

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (u : M.G →* Perm m)
    {K : M.NormalNode} {a R : ℕ}

def colorCode (C : M.LetterCover) :=
  Codec.nat.list.put ((List.finRange C.count).map fun i => (C.letters.color i).val)

def coverCode (C : M.LetterCover) :=
  Codec.nat.put C.count ++ (Codec.nat.put C.colors ++
    (Driver.frame (colorCode C) ++
      (Driver.frame ((Codec.permutation m).list.put (C.gens.map u)) ++
        (Codec.permutation C.count).list.put (C.input.generators.map C.letters.perm))))

def quotientCode (n : ℕ) (f : M.G →* Perm n) (C : M.LetterCover) :=
  Codec.nat.put n ++ (Driver.frame ((Codec.permutation n).list.put (M.gens.map f)) ++
    coverCode u C)

def advanceCode (A : M.Advance K a R) :=
  Driver.frame (gens u A.next) ++ quotientCode u A.quotient.size A.quotient.map A.packet.cover

def packedCode (B : M.Packing K a R) :=
  quotientCode u B.size B.map B.packet.cover

end

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {K : ∀ a, (M a).NormalNode} {a R : α → ℕ}

structure Covered (Γ : Context α) (u : ∀ i, (M i).G →* Perm (m i))
    (C : ∀ i, (M i).LetterCover) : Prop where
  count : Num Γ (fun i => (C i).count)
  colors : Num Γ (fun i => (C i).colors)
  color : Word Γ (fun i => colorCode (C i))
  gens : PermList Γ (fun i => (C i).gens.map (u i))
  letters : PermList Γ (fun i => (C i).input.generators.map (C i).letters.perm)

structure Packed (Γ : Context α) (u : ∀ i, (M i).G →* Perm (m i))
    (B : ∀ i, (M i).Packing (K i) (a i) (R i)) : Prop where
  size : Num Γ (fun i => (B i).size)
  maps : PermList Γ (fun i => (M i).gens.map (B i).map)
  cover : Covered Γ u (fun i => (B i).packet.cover)

structure Advanced (Γ : Context α) (u : ∀ i, (M i).G →* Perm (m i))
    (A : ∀ i, (M i).Advance (K i) (a i) (R i)) : Prop where
  next : PermList Γ (fun i => (A i).next.gens.map (u i))
  size : Num Γ (fun i => (A i).quotient.size)
  maps : PermList Γ (fun i => (M i).gens.map (A i).quotient.map)
  cover : Covered Γ u (fun i => (A i).packet.cover)

namespace Covered

variable {C : ∀ i, (M i).LetterCover}
omit [∀ a, DecidableEq (P a)]

theorem read (h : Word Γ (fun i => coverCode (u i) (C i))) : Covered Γ u C := by
  unfold coverCode at h
  obtain ⟨hn,r⟩ := Labels.readNat h
  obtain ⟨hc,r⟩ := Labels.readNat r
  obtain ⟨ht,r⟩ := Fields.split r
  obtain ⟨hg,hp⟩ := Fields.split r
  exact ⟨hn,hc,ht,hg,hp⟩

theorem write (h : Covered Γ u C) : Word Γ (fun i => coverCode (u i) (C i)) :=
  h.count.put.append (h.colors.put.append
    ((Fields.frame_word h.color).append ((Fields.frame_word h.gens).append h.letters)))

end Covered

namespace Packed

omit [∀ a, DecidableEq (P a)]

variable {B : ∀ i, (M i).Packing (K i) (a i) (R i)}

theorem read (h : Word Γ (fun i => packedCode (u i) (B i))) : Packed Γ u B := by
  unfold packedCode quotientCode at h
  obtain ⟨hn,r⟩ := Labels.readNat h
  obtain ⟨hm,hc⟩ := Fields.split r
  exact ⟨hn,hm,Covered.read hc⟩

theorem write (h : Packed Γ u B) : Word Γ (fun i => packedCode (u i) (B i)) :=
  h.size.put.append ((Fields.frame_word h.maps).append h.cover.write)

end Packed

namespace Advanced

variable {A : ∀ i, (M i).Advance (K i) (a i) (R i)}

theorem read (h : Word Γ (fun i => advanceCode (u i) (A i))) : Advanced Γ u A := by
  unfold advanceCode quotientCode at h
  obtain ⟨hg,r⟩ := Fields.split h
  obtain ⟨hn,r⟩ := Labels.readNat r
  obtain ⟨hm,hc⟩ := Fields.split r
  exact ⟨hg,hn,hm,Covered.read hc⟩

theorem write (h : Advanced Γ u A) : Word Γ (fun i => advanceCode (u i) (A i)) :=
  (Fields.frame_word h.next).append (h.size.put.append
    ((Fields.frame_word h.maps).append h.cover.write))

end Advanced
end GI.RAM.First.Quartic.Inflation.Affine.Principal
