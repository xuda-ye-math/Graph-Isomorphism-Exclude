module

public import GIMachine.First.Direct.Extension.Columns
public import GIMachine.First.Align.Transport
public import GIMachine.First.Align.Project
public import GIMachine.First.Adjusted.Columns
public import GIMachine.First.Seed.Projection

@[expose] public section

/-!
# Exact stabilizer columns from paired generator lists

Orbit transport to the starting point always succeeds. Removing the
representative leaves the original ordered Schreier list. The first
projection need not be faithful until the subsequent compression.
-/

noncomputable section

namespace GI.RAM.First.Direct.Extension

open Formula Image GI.Tables GI.Faithful

variable {α : Type} {Γ : Context α} {d s m n : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (ρ : ∀ i, RightAction (G i) (Fin (m i)))
    (a : ∀ i, Fin (m i)) (φ : ∀ i, G i →* Perm (n i))

theorem hit (i : α) : ∃ z, transporter (R i) (ρ i) (a i) (a i) = some z := by
  have h := transporter_exact (R i) (ρ i) (a i) (a i)
  have one : (1 : G i) ∈ {g | (ρ i).act (a i) g = a i} := (ρ i).act_one _
  rw [← h] at one
  cases e : transporter (R i) (ρ i) (a i) (a i) with
  | none => rw [e] at one; exact (show False from one).elim
  | some z => exact ⟨z,rfl⟩

theorem ordered (hn : Num Γ n) (hm : Num Γ m) (ha : Num Γ (fun i => (a i).val))
    (h : Scan.Batch Γ (fun i => (R i).gens.map ((φ i).prod (ρ i).toPerm))) :
    PermList Γ (fun i => ((Fixed.Scope.stabilizer (R i) (ρ i) (a i)).gens.map
      (fun g => φ i g.val))) := by
  let P := fun i => (R i).gens.map ((φ i).prod (ρ i).toPerm)
  have header : Word Γ (fun i => Request.header (P i)) := hn.put.append (hm.put.append h)
  have ix := (ha.add (Num.const _ 1)).put
  have req : Word Γ (fun i => Align.request (P i) (a i) (a i)) :=
    header.append (ix.append ix)
  choose z hz using hit R ρ a
  let gs := fun i => Align.values (ρ i) (a i) (φ i) (Layer.stabilizerList (R i) (ρ i) (a i))
  have ans : Word Γ (fun i => Align.coset (gs i) (φ i (z i).rep)) := by
    apply ((Align.transport_word (ps := P) (i := a) (j := a) req).drop (Num.const _ 1)).congr
    intro i
    unfold P
    rw [Align.projected_some (R i) (ρ i) (a i) (a i) (φ i) (hz i)]
    rfl
  apply (Restrict.before_word ans (Align.shift_word hn ans)).congr
  intro i
  rw [Align.shift_eq]
  exact Restrict.before_append _ _

theorem compressed (hs : Num Γ s) (hm : Num Γ m) (ha : Num Γ (fun i => (a i).val))
    (h : Scan.Batch Γ (fun i => (R i).gens.map ((R i).action.prod (ρ i).toPerm))) :
    PermList Γ (fun i => (Fixed.Scope.stabilizer (R i) (ρ i) (a i)).base.gens.map
      (Fixed.Scope.stabilizer (R i) (ρ i) (a i)).base.action) := by
  have hraw := ordered R ρ a (fun i => (R i).action) hs hm ha h
  apply Word.congr (hraw.compressed hs)
  intro i
  let S := Fixed.Scope.stabilizer (R i) (ρ i) (a i)
  exact congrArg (Codec.permutation _).list.put (Fibers.compress_map S.raw S.gens).symm

end GI.RAM.First.Direct.Extension
