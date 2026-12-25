module

public import GIMachine.First.Align.Restriction
public import GIMachine.First.Align.Raw

@[expose] public section

/-!
# The entire transported matrix

Every output row is selected from the source fiber. Every output
column uses the transported source index. The proof uses the exact
encoded option values, including all absent entries.
-/

namespace GI.RAM.First.Align

open GI.Tables
open GI.Faithful (Payload)

theorem matrix_tabulate {α : Type} {q : ℕ} (c : Codec α) (M : Fin q → Fin q → α)
    (f : ℕ → ℕ → Bits) (hf : ∀ i j : Fin q, f i.val j.val = c.put (M i j)) :
    Codec.nat.put q ++ (List.range q).flatMap (fun i =>
      Codec.nat.put q ++ (List.range q).flatMap (f i)) = ((c.vector q).vector q).put M := by
  change _ = Codec.nat.put (List.ofFn M).length ++ (List.ofFn M).flatMap (c.vector q).put
  rw [List.length_ofFn]
  apply congrArg (List.append _)
  apply Meet.produce
  intro i
  change _ = Codec.nat.put (List.ofFn (M i)).length ++ (List.ofFn (M i)).flatMap c.put
  rw [List.length_ofFn]
  exact congrArg (List.append _) (Meet.produce _ _ _ (hf i))

variable {G : Type} [Group G] {s m n : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (l : List (σ.stabilizer a)) (u : G)
    (ps : Tables.Columns s n) (c : Matrix s n)

theorem grid_eq :
    grid ⟨s,n,ps,c⟩ (sourceRows p a) (coset (values σ a ρ.toPerm l) (ρ.toPerm u)) =
    (Packet.matrixCodec s (p.children a).points.length).put
      (fun i j => c ((p.children a).atRow i) (ρ.act ((p.children a).atRow j) u)) := by
  unfold grid gridRow
  simp only [source_length]
  apply matrix_tabulate (Payload.cosetCodec s).option
  intro i j
  unfold cellBits
  change Restrict.cell s n _ (Restrict.atIndex (sourceRows p a) i.val)
    (targetIndex n _ _ j.val) = _
  rw [source_at,target_eq]
  exact Restrict.cell_eq ⟨s,n,ps,c⟩ _ _

end GI.RAM.First.Align
