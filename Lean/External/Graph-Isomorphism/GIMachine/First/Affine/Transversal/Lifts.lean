module

public import GIMachine.First.Affine.Transversal.Prune

@[expose] public section

/-!
# Ordered lifts from a supplied upper bound

A bound on the section order suffices. All additional search rounds
after saturation leave the ordered list unchanged. No order of the
full group is supplied or enumerated.
-/

namespace GI.RAM.First.Affine.Transversal

open Formula GI.Tables

namespace Job

variable (z : Job)

def stage (i : ℕ) :=
  letI := z.A.membership z.S
  Fixed.Transversal.list z.B z.A.upper i

def state (i : ℕ) :=
  (Packet.columnCodec z.s z.n).list.put ((z.stage i).map z.col)

theorem stage_length (i : ℕ) : (z.stage i).length ≤ z.reps.length := by
  let := z.S.finite
  let := z.A.membership z.S
  rw [reps, L, Fixed.Factor.count]
  exact Fixed.Transversal.list_length z.A.upper z.A.high i

theorem stage_final : z.stage z.bound = z.reps := by
  let := z.A.membership z.S
  have hb : z.A.order z.S ≤ z.bound := by
    rw [Fixed.Factor.order_exact, ← z.A.count z.S]
    exact z.cap
  have p : z.reps <+: z.stage z.bound :=
    Sift.stages_extend (Fixed.Transversal.right z.B) 1 z.A.upper hb
  exact (p.sublist.eq_of_length_le (z.stage_length _)).symm

theorem state_length (i : ℕ) : (z.state i).length ≤ Scan.bound z.s z.n z.bound := by
  have h : ((z.stage i).map z.col).length ≤ z.bound := by
    rw [List.length_map]
    exact (z.stage_length i).trans z.cap
  exact (Scan.batch_bound _).trans (Nat.add_le_add (Nat.add_le_add h (by decide))
    (Nat.mul_le_mul_right _ h))

end Job

variable {α : Type} {Γ : Context α} {z : α → Job}

theorem seed (h : Data Γ z) : Word Γ (fun a => (z a).state 0) := by
  apply ((Num.const Γ 1).put.append (Scan.Record.identity h.size h.rows).word).congr
  intro a
  change _ = (Packet.columnCodec (z a).s (z a).n).list.put ([1].map (z a).col)
  rw [List.map_singleton,map_one]
  change _ = Codec.nat.put 1 ++ ((Packet.columnCodec (z a).s (z a).n).put 1 ++ [])
  rw [List.append_nil]

theorem next (h : Data Γ z) (i : α → ℕ) (hw : Word Γ (fun a => (z a).state (i a))) :
    Word Γ (fun a => (z a).state (i a+1)) :=
  pruned h (expanded h (l := fun a => (z a).stage (i a)) hw)

theorem lifts (h : Data Γ z) : Columns Γ z (fun a => (z a).reps) := by
  let w := fun a i => (z a).state i
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun b => w b.1 b.2)
  have hd : Data Δ (fun b => z b.1) := h.pull Prod.fst some (fun _ _ => rfl)
  have hs := next hd Prod.snd (Word.input Δ none)
  apply (Word.iterate (v := w) (seed h) h.limit hs (Scan.bound_num h.size h.rows h.limit)
    (fun a i _ => (z a).state_length i)).congr
  intro a
  simp only [w, Job.state, Job.stage_final]

end GI.RAM.First.Affine.Transversal
