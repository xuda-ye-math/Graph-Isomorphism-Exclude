module

public import GIMachine.First.Quartic.Restriction.Wire
public import GIMachine.First.Align.Transport
public import GIMachine.First.Align.Project
public import GIMachine.First.Atom.Probe.Tables
public import GIMachine.First.Seed.Projection

@[expose] public section

/-!
# Transporters and stabilizers of a transitive row action

Use the pair-based transporter with the original numbering as its first
column. The ordered Schreier generators precede the chosen representative.
A query from the distinguished row to itself supplies the stabilizer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Transitive

open GI.Faithful (Perm Numbered)
open GI.Tables Formula Image

theorem reached {H : Type} [Group H] {d p k : ℕ} (R : Numbered d p H)
    (τ : RightAction H (Fin k)) (a b : Fin k) (ht : ∀ j, ∃ g, τ.act a g = j) :
    transporter R τ a b =
      some ⟨Sift.stabilizerList τ a R.gens,Label.Orbit.label τ R.gens a b⟩ := by
  unfold transporter Label.Orbit.label
  cases e : (Sift.orbitReps τ a R.gens).find? (fun u => decide (τ.act a u = b)) with
  | some u => rfl
  | none =>
    obtain ⟨g,hg⟩ := ht b
    obtain ⟨u,hu,he⟩ := Sift.orbitReps_complete τ a R.gens
      (show g ∈ listGroup R.gens by rw [R.generated]; exact Subgroup.mem_top _)
    exact False.elim (List.find?_eq_none.mp e u hu (decide_eq_true (he.trans hg)))

variable {α : Type} {Γ : Context α} {d p k : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    (R : ∀ i, Numbered (d i) (p i) (H i)) (τ : ∀ i, RightAction (H i) (Fin (k i)))
    (a : ∀ i, Fin (k i))
    (ht : ∀ i j, ∃ g, (τ i).act (a i) g = j)
    (hp : Num Γ p) (hk : Num Γ k) (ha : Num Γ (fun i => (a i).val))
    (hc : Scan.Batch Γ (fun i => (R i).gens.map ((R i).action.prod (τ i).toPerm)))

include ht hp hk ha hc

theorem transport (b : ∀ i, Fin (k i)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => Align.coset
      ((Sift.stabilizerList (τ i) (a i) (R i).gens).map (R i).action)
      ((R i).action (Label.Orbit.label (τ i) (R i).gens (a i) (b i)))) := by
  let P := fun i => (R i).gens.map ((R i).action.prod (τ i).toPerm)
  have header : Word Γ (fun i => Request.header (P i)) := hp.put.append (hk.put.append hc)
  have req : Word Γ (fun i => Align.request (P i) (a i) (b i)) :=
    header.append ((ha.add (Num.const _ 1)).put.append (hb.add (Num.const _ 1)).put)
  apply ((Align.transport_word (ps := P) (i := a) (j := b) req).drop (Num.const _ 1)).congr
  intro i
  unfold P
  rw [Align.reply, Align.projected, reached (R i) (τ i) (a i) (b i) (ht i)]
  rfl

theorem actors :
    PermList Γ (fun i => (Fibers.compress (R i)
      (Sift.stabilizerList (τ i) (a i) (R i).gens)).map (R i).action) := by
  have h := transport R τ a ht hp hk ha hc a ha
  have raw : PermList Γ (fun i =>
      (Sift.stabilizerList (τ i) (a i) (R i).gens).map (R i).action) := by
    apply (Restrict.before_word h (Align.shift_word hp h)).congr
    intro i
    rw [Align.shift_eq]
    exact Restrict.before_append _ _
  apply Word.congr (raw.compressed hp)
  exact fun i => congrArg (Codec.permutation _).list.put (Fibers.compress_map _ _).symm

set_option maxHeartbeats 420000 in
theorem side : Word Γ (fun i => Restriction.side (R i)
    (Label.Orbit.side (τ i) (R i).gens (a i))) := by
  let n := fun i => (List.finRange (k i)).length
  have hn : Num Γ n := hk.congr (fun _ => List.length_finRange.symm)
  apply Atom.Probe.mapTables (l := fun i => List.finRange (k i))
    (fun i j => (R i).action (Label.Orbit.label (τ i) (R i).gens (a i) j)) hn
  let b := fun z : Σ i, Fin (n i) => (List.finRange (k z.1)).get z.2
  have hb : Num (Γ.bindFin n) (fun z => (b z).val) := by
    apply (Num.finIndex Γ n).congr
    intro z
    simp only [b,List.get_eq_getElem,List.getElem_finRange]
    rfl
  have h := transport (Γ := Γ.bindFin n) (fun z => R z.1) (fun z => τ z.1) (fun z => a z.1)
    (fun z => ht z.1) (hp.liftFin n) (hk.liftFin n) (ha.liftFin n) (hc.liftFin n) b hb
  exact (Align.shift_word (hp.liftFin n) h).congr (fun _ => Align.shift_eq _ _)

end GI.RAM.First.Quartic.Transitive
