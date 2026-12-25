module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Projection
public import GIReduce.Abelian.Types.LocalKernel

@[expose] public section

/-!
# The two outputs of the local recovery algorithm

Paired sifting is run on the generator list in the reply, in its
original order. Dropping the membership proofs on the returned kernel
recovers exactly the list of the ordinary paired algorithm.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

open GI.RAM GI.RAM.Formula GI.Faithful GI.RAM.First GI.RAM.First.Image
open GI.RAM.ShortRead GI.Quartic.Large.Linear

variable {α : Type} {Γ : Formula.Context α} {G : α → Type} [∀ i, Group (G i)]
    {n k : α → ℕ} (f : ∀ i, G i →* Perm (n i))

open GI.Abelian.Types

variable {Q : α → Type} [∀ i, Group (Q i)] {m : α → ℕ}
    (v : ∀ i, Q i →* Perm (m i))
    (hf : ∀ i, Function.Injective (f i)) (hv : ∀ i, Function.Injective (v i))
    (H : ∀ i, Subgroup (G i)) (p : ∀ i, Projection (H i) (Q i))
    (hn : Num Γ n) (hm : Num Γ m) (b : ∀ i, GI.Tables.Answer (G i))
    (hb : Word Γ (fun i => Jobs.response (f i) (b i)))
    (ht : Word Γ (fun i => Jobs.response ((v i).comp (p i).π) (b i)))

omit hf hv in
theorem as_composed (φ : ∀ i, G i →* Q i)
    (hx : Word Γ (fun i => Jobs.response (v i) ((b i).map (GeneratorCoset.project (φ i))))) :
    Word Γ (fun i => Jobs.response ((v i).comp (φ i)) (b i)) := by
  apply hx.congr
  intro i
  cases b i with
  | none => rfl
  | some u =>
    simp only [Jobs.response,Option.map_some,GeneratorCoset.project,List.map_map]
    rfl

theorem restricted_map {U V : Type} [Group U] [Group V] {K : Subgroup U}
    {P : Projection K V} (L : P.Recovery) {l : ℕ} (u : U →* Perm l) (xs : List U) :
    (L.restricted xs).map (u.comp K.subtype) = (L.run xs).kernel.map u := by
  have he : (L.restricted xs).map K.subtype = (L.run xs).kernel := by
    rw [Projection.Recovery.restricted,List.map_map]
    exact (List.attach_map_val (l := (L.run xs).kernel) (f := id)).trans (List.map_id _)
  exact (List.map_map (l := L.restricted xs) (f := K.subtype) (g := u)).symm.trans
    (congrArg (List.map u) he)

include hn hm hb ht

theorem pick (q : ∀ i, Q i) (hq : Scan.Table Γ (fun i => v i (q i))) :
    Scan.Table Γ (fun i => f i
      (((p i).recover (f i) (v i) (hf i) (hv i)).pick (b i) (q i))) := by
  let c := fun i => (b i).getD ⟨[],1⟩
  obtain ⟨hl,hr⟩ := parts f b hn hb
  obtain ⟨hx,hy⟩ := parts (fun i => (v i).comp (p i).π) b hm ht
  have he := Pullback.representative f v hf hv (fun i => (p i).π)
    (fun i => (c i).generators) hn hm hl hx (fun i => (c i).rep) q hr hy hq
  apply (hb.iteTop he (Scan.Table.identity hn)).congr
  intro i
  dsimp only [c]
  cases b i with
  | none =>
    change _ = (Codec.permutation _).put (f i 1)
    rw [map_one]
    rfl
  | some e => rfl

theorem kernel :
    PermList Γ (fun i =>
      (((p i).recover (f i) (v i) (hf i) (hv i)).kernel (b i)).map
        ((f i).comp (H i).subtype)) := by
  let c := fun i => (b i).getD ⟨[],1⟩
  obtain ⟨hl,_⟩ := parts f b hn hb
  obtain ⟨hx,_⟩ := parts (fun i => (v i).comp (p i).π) b hm ht
  have he := Pullback.kernelList f v hf hv (fun i => (p i).π)
    (fun i => (c i).generators) hn hm hl hx
  apply (hb.iteTop he (PermList.empty n)).congr
  intro i
  dsimp only [c]
  cases b i with
  | none => rfl
  | some e =>
    let L := (p i).recover (f i) (v i) (hf i) (hv i)
    exact congrArg (Codec.permutation _).list.put (restricted_map L (f i) e.generators).symm

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

