module

public import GIMachine.First.Affine.Refine.Cosets.Rounds

@[expose] public section

/-!
# Running the coset search in the numbered model

The program starts from the identity and iterates once per unit of the
supplied cap. The stored list never exceeds the cap. Intermediate
expansion and pruning are polynomial operations on that stored state.
-/

namespace GI.RAM.First.Affine.Refine.Cosets

open Formula GI.Tables.Fixed Image

variable {d k : ℕ} {x : ImageTask d k} (B U : Node x)

def encode (cap i : ℕ) :=
  (Codec.permutation x.b).list.put ((round B U cap i).map x.P.subtype)

theorem bound (cap i : ℕ) :
    (encode B U cap i).length ≤ cap+1+cap*((x.b+1)*(x.b+1)) := by
  have h : ((round B U cap i).map x.P.subtype).length ≤ cap := by
    rw [List.length_map]
    exact length B U cap i
  apply ((Codec.permutation x.b).list_length_le _ ((x.b+1)*(x.b+1)) (fun g _ => ?_)).trans
  · exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h)
  · rw [← pow_two]
    exact Tables.Size.permutation le_rfl g

variable {α : Type} {Γ : Context α} {D K : α → ℕ}
    {X : (a : α) → ImageTask (D a) (K a)}
    {L V : (a : α) → Node (X a)} {n : α → ℕ}

theorem seed (h : Image.Data Γ X) :
    Visible Γ X (fun _ => [1]) := by
  have hi := (PermList.empty (fun a => (X a).b) (Γ := Γ)).cons
    (Scan.Table.identity h.size)
  apply Word.congr hi
  intro a
  dsimp only
  rw [List.map_singleton,map_one]

theorem begin_search (h : Image.Data Γ X) (L V : (a : α) → Node (X a)) (hc : Num Γ n) :
    Word Γ (fun a => encode (L a) (V a) (n a) 0) :=
  trimmed hc (seed h)

theorem next (h : Image.Data Γ X) (hb : Given Γ X L) (hu : Given Γ X V)
    (hc : Num Γ n) (i : α → ℕ)
    (old : Word Γ (fun a => encode (L a) (V a) (n a) (i a))) :
    Word Γ (fun a => encode (L a) (V a) (n a) (i a+1)) := by
  have run := advance h hb hu (xs := fun a => round (L a) (V a) (n a) (i a)) old hc
  exact Word.congr run (fun a => by simp only [encode,round_succ])

theorem run (h : Image.Data Γ X) (hb : Given Γ X L) (hu : Given Γ X V)
    (hc : Num Γ n) :
    Visible Γ X (fun a => round (L a) (V a) (n a) (n a)) := by
  let v := fun a => encode (L a) (V a) (n a)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have hd : Image.Data Δ (fun z => X z.1) :=
    ⟨h.size.pull Prod.fst some (fun _ _ => rfl), h.bound.pull Prod.fst some (fun _ _ => rfl),
      Word.pull h.ambient Prod.fst some (fun _ _ => rfl)⟩
  have hl : Given Δ (fun z => X z.1) (fun z => L z.1) :=
    Word.pull hb Prod.fst some (fun _ _ => rfl)
  have hv : Given Δ (fun z => X z.1) (fun z => V z.1) :=
    Word.pull hu Prod.fst some (fun _ _ => rfl)
  have hm : Num Δ (fun z => n z.1) := hc.pull Prod.fst some (fun _ _ => rfl)
  have hs := next hd hl hv hm Prod.snd (Word.input Δ none)
  have w := h.size.add (Num.const _ 1)
  exact Word.iterate (v := v) (begin_search h L V hc) hc hs
    ((hc.add (Num.const _ 1)).add (hc.mul (w.mul w)))
    (fun _ _ _ => bound _ _ _ _)

end GI.RAM.First.Affine.Refine.Cosets
