module

public import Isomorphism.LogSquared.ExplicitRAM.Close
public import GIMachine.First.Scan.Columns

@[expose] public section

/-!
# Aligning the two generator columns without a group enumeration
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}

variable {X : α → Type} {l : ∀ i, List (X i)}

theorem mapped (f : ∀ i, X i → Perm (v i))
    (hv : Num Γ v) (h : PermList Γ (fun i => (l i).map (f i))) :
    Scan.Table (Γ.bindFin fun i => (l i).length) (fun z => f z.1 ((l z.1).get z.2)) := by
  let k := fun i => (l i).length
  let ix : ∀ z : Σ i, Fin (k i), Fin ((l z.1).map (f z.1)).length :=
    fun z => z.2.cast (List.length_map _).symm
  have r := (h.liftFin k).get (hv.liftFin k) (i := ix) (Num.finIndex Γ k)
  apply Word.congr r
  intro z
  simp [List.get_eq_getElem,ix]

theorem columns (f : ∀ i, X i → Perm (v i)) (g : ∀ i, X i → Perm (n i))
    (hv : Num Γ v) (hn : Num Γ n) (hf : PermList Γ (fun i => (l i).map (f i)))
    (hg : PermList Γ (fun i => (l i).map (g i))) :
    Scan.Batch Γ (fun i => (l i).map (fun x => (f i x,g i x))) := by
  have len : Num Γ (fun i => (l i).length) := hf.count.congr (fun _ => List.length_map _)
  have left := mapped (l := l) f hv hf
  have right := mapped (l := l) g hn hg
  have H := Restrict.flatMap_word (l := l) (f := fun i x =>
    (Tables.Packet.columnCodec (v i) (n i)).put (f i x,g i x)) len (Word.append left right)
  apply Word.congr (len.put.append H)
  intro i
  simp only [Codec.list,List.length_map,List.flatMap_map]

variable {ρ : ∀ i, RightAction (c i).denote (Fin (n i))}

def paired {m r : ℕ} (c : Cover (Fin m)) (ρ : RightAction c.denote (Fin r)) :=
  c.generators.map (c.group.subtype.prod (ρ.comap c.project).toPerm)

theorem Given.paired (h : Given Γ c) (hn : Num Γ n)
    (hg : Word Γ (fun i => images (c i) (ρ i))) :
    Scan.Batch Γ (fun i => Wire.paired (c i) (ρ i)) :=
  columns (l := fun i => (c i).generators) (fun i => (c i).group.subtype)
    (fun i x => (ρ i).toPerm ((c i).project x)) h.degree hn h.gens hg

end GI.LogSquared.Explicit.Wire
end
