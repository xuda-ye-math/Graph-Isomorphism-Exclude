module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Response
public import Isomorphism.First.Quartic.First.Linear.Jobs.Chart
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIReduce.Abelian.Preliminary.Dialogue

@[expose] public section

/-!
# Normalization and restoration on numbered preliminary requests

The left subgroup supplies the lift and its kernel. The top image
of the right representative determines a single pivot, shared by the
question and the returning translation.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Abelian.Preliminary

variable {α : Type} {Γ : Formula.Context α} {H Q : α → Type}
    [∀ i, Group (H i)] [∀ i, Group (Q i)] {n m : α → ℕ}
    (f : ∀ i, H i →* Perm (n i)) (v : ∀ i, Q i →* Perm (m i))
    (θ : ∀ i, H i →* Q i) (r : ∀ i, Request (H i))

structure Address (Γ : Formula.Context α) : Prop where
  degree : Num Γ n
  size : Num Γ m
  left : PermList Γ (fun i => (r i).first.map (f i))
  leftTop : PermList Γ (fun i => (r i).first.map ((v i).comp (θ i)))
  right : Word Γ (fun i => Pullback.coset (f i) (r i).second)
  rightTop : Word Γ (fun i => Pullback.coset ((v i).comp (θ i)) (r i).second)

namespace Address

variable {f v θ r} (h : Address f v θ r Γ)
    (hf : ∀ i, Function.Injective (f i)) (hv : ∀ i, Function.Injective (v i))

include h

theorem pivot :
    Scan.Table Γ (fun i => f i ((r i).anchor (θ i) (Lifts.compute (f i) (v i) (hf i) (hv i) (θ i) (r i).first))) :=
  Pullback.preimage f v hf hv θ (fun i => (r i).first) h.degree h.size h.left h.leftTop
    (fun i => θ i (r i).second.rep)
    (Pullback.parts (fun i => (v i).comp (θ i)) (fun i => (r i).second)
      h.size h.rightTop).2

theorem first :
    PermList Γ (fun i => ((r i).rebase (θ i) (Lifts.compute (f i) (v i) (hf i) (hv i) (θ i) (r i).first)).first.map (f i)) := by
  have hl : PermList Γ (fun i => ((r i).second.generators.map (θ i)).map (v i)) := by
    apply Word.congr (Pullback.parts (fun i => (v i).comp (θ i)) (fun i => (r i).second)
      h.size h.rightTop).1
    intro i
    simp only [List.map_map]
    rfl
  have hs := Pullback.pickList f v hf hv θ (fun i => (r i).first) h.degree h.size
    h.left h.leftTop (fun i => (r i).second.generators.map (θ i)) hl
  have hk := Pullback.kernelList f v hf hv θ (fun i => (r i).first) h.degree h.size
    h.left h.leftTop
  apply Word.congr (hs.append hk)
  intro i
  simp only [Request.rebase,List.map_append,List.map_map,Function.comp_def]

theorem second :
    Word Γ (fun i => Pullback.coset (f i) ((r i).rebase (θ i) (Lifts.compute (f i) (v i) (hf i) (hv i) (θ i) (r i).first)).second) := by
  obtain ⟨hl,hr⟩ := Pullback.parts f (fun i => (r i).second) h.degree h.right
  have he := hr.mul ((h.pivot hf hv).inv h.degree) h.degree
  apply (Word.append hl he).congr
  intro i
  simp only [Pullback.coset,Payload.cosetCodec,Codec.via,Codec.pair,
    GeneratorCoset.project,Request.rebase,map_mul,map_inv]

theorem request :
    Word Γ (fun i => (Jobs.requestCodec (n i)).put
      (((r i).rebase (θ i) (Lifts.compute (f i) (v i) (hf i) (hv i) (θ i) (r i).first)).first.map (f i),
        ((r i).rebase (θ i) (Lifts.compute (f i) (v i) (hf i) (hv i) (θ i) (r i).first)).second.project (f i))) :=
  Word.append (h.first hf hv) (h.second hf hv)

theorem restore (b : ∀ i, GI.Tables.Answer (H i))
    (hb : Word Γ (fun i => Jobs.response (f i) (b i))) :
    Word Γ (fun i => Jobs.response (f i) ((r i).restore (θ i) (Lifts.compute (f i) (v i) (hf i) (hv i) (θ i) (r i).first) (b i))) :=
  Solvable.shift f (fun i => MonoidHom.id (H i))
    (fun i => (r i).anchor (θ i) (Lifts.compute (f i) (v i) (hf i) (hv i) (θ i) (r i).first)) b h.degree (h.pivot hf hv) hb

end Address

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
