module

public import GIMachine.First.Quartic.Restriction.Fragment
public import GIMachine.First.Quartic.Restriction.Resume

@[expose] public section

/-!
# Refinement jobs and the ordered batch of restrictions

Cell tasks receive the lower generators, both fragment representatives,
and the source cell. After tabulation, the upper subgroup determines the
two fibers passed to each child.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

open Formula

variable {α : Type} {Γ : Context α} {H I J : α → Type} [∀ a, Group (H a)]
    {d p : α → ℕ} {R : ∀ a, Numbered (d a) (p a) (H a)}
    {L : ∀ a, Side (H a) (I a)} {B : ∀ a, Side (H a) (J a)}
    {c : ∀ a, Grid (H a) (I a) (J a)}

variable {M K P Q : ∀ a, Subgroup (H a)}
    {e : ∀ a, Refinement (M a) (K a) (P a) (Q a)}

theorem read_refine (h : Word Γ (fun a => refineInput (R a) (L a) (B a) (c a) (e a))) :
    Num Γ p ∧ Word Γ (fun a => perms (R a) (e a).lower.gens) ∧
      Word Γ (fun a => perms (R a) (e a).upper.gens) ∧
      Word Γ (fun a => perms (R a) (e a).reps) ∧
      Word Γ (fun a => rect (R a) (L a) (B a) (c a)) := by
  obtain ⟨hp,h⟩ := First.Labels.readNat h
  obtain ⟨h,hr⟩ := First.Labels.readPair h
  obtain ⟨hl,h⟩ := First.Labels.readPair h
  obtain ⟨hu,he⟩ := First.Labels.readPair h
  exact ⟨hp,hl,hu,he,hr⟩

theorem cell_jobs {ambient : α → Bits}
    (h : Word Γ (fun a => First.Labels.pair (ambient a)
      (refineInput (R a) (L a) (B a) (c a) (e a)))) :
    Word Γ (fun a => cellJobs (R a) (L a) (B a) (c a) (e a) (ambient a)) := by
  obtain ⟨hw,h⟩ := First.Labels.readPair h
  obtain ⟨hp,hn,_,he,hr⟩ := read_refine h
  obtain ⟨hl,hb,hc⟩ := read_rect hr
  let l := fun a => ((L a).fragments (e a).reps).rows
  let b := fun a => ((B a).fragments (e a).reps).rows
  let k := fun a => (l a).length
  let t := fun z : Σ a, Fin (k a) => (b z.1).length
  let Δ := Γ.bindFin k
  let job := fun a x y => Driver.frame
    (First.Labels.pair (ambient a) (request (R a) (L a) (B a) (c a) (e a).lower x y))
  have hm := request_word (Γ := Δ.bindFin t) (H := fun z => H z.1.1)
    (I := fun z => I z.1.1) (L := fun z => L z.1.1)
    (J := fun z => J z.1.1) (B := fun z => B z.1.1)
    (d := fun z => d z.1.1) (p := fun z => p z.1.1)
    (R := fun z => R z.1.1) (c := fun z => c z.1.1)
    (P := fun z => P z.1.1) (n := fun z => (e z.1.1).lower)
    (b := fun z => (e z.1.1).reps) (i := fun z => z.1.2) (j := fun z => z.2)
    ((hp.liftFin k).liftFin t) ((hl.liftFin k).liftFin t)
    ((hb.liftFin k).liftFin t) ((hc.liftFin k).liftFin t)
    ((he.liftFin k).liftFin t) ((hn.liftFin k).liftFin t)
    ((Num.finIndex Γ k).liftFin t) (Num.finIndex Δ t)
  have item := frame_word (First.Labels.writePair ((hw.liftFin k).liftFin t) hm)
  have row := Restrict.flatMap_word (Γ := Δ) (β := fun z => J z.1 × H z.1) (l := fun z => b z.1)
    (f := fun z => job z.1 ((l z.1).get z.2)) ((fragment_count hb he).liftFin k) item
  apply (Restrict.flatMap_word (l := l) (f := fun a x => (b a).flatMap (job a x))
    (fragment_count hl he) row).congr
  intro a
  simp only [cellJobs,SProd.sprod,List.product,List.flatMap_assoc,List.flatMap_map]
  rfl

theorem head_word (hp : Num Γ p) (hl : Word Γ (fun a => side (R a) (L a)))
    {u : ∀ a, I a} {tail : ∀ a, List (I a)}
    (he : ∀ a, (L a).rows = u a :: tail a) :
    Scan.Table Γ (fun a => (R a).action ((L a).label (u a))) := by
  let i : ∀ a, Fin (L a).rows.length := fun a => ⟨0, by rw [he a,List.length_cons]; omega⟩
  have hx := side_get hl hp (i := i) (Num.const _ 0)
  apply Word.congr hx
  intro a
  have e : (L a).rows.get (i a) = u a := by
    simp only [List.get_eq_getElem, i, he, List.getElem_cons_zero]
  exact congrArg (fun x => (Codec.permutation (p a)).put ((R a).action ((L a).label x))) e

theorem refine_resume [∀ a, DecidablePred (· ∈ Q a)]
    {u : ∀ a, I a × H a} {tail : ∀ a, List (I a × H a)}
    (he : ∀ a, ((L a).fragments (e a).reps).rows = u a :: tail a)
    {c' : ∀ a, Grid (H a) (I a × H a) (J a × H a)}
    (h : Word Γ (fun a => First.Labels.pair (refineInput (R a) (L a) (B a) (c a) (e a))
      (responses (R a) ((L a).fragments (e a).reps) ((B a).fragments (e a).reps) (c' a)))) :
    Word Γ (fun a => refineJobs (R a) (L a) (B a) (c' a) (e a) (u a)) := by
  obtain ⟨h0,h1⟩ := First.Labels.readPair h
  obtain ⟨hp,_,hn,hb,hr⟩ := read_refine h0
  obtain ⟨hL,hB,_⟩ := read_rect hr
  have hl := fragments_word hp hL hb
  have ht := fragments_word hp hB hb
  have hm := responses_rect hl ht h1
  exact targets_jobs (n := fun a => (e a).upper) (x := u) hp hn hm (head_word hp hl he)

theorem refine_empty (h : Word Γ (fun a => refineInput (R a) (L a) (B a) (c a) (e a))) :
    Num Γ (fun a => Image.bit (((L a).fragments (e a).reps).rows = [])) ∧
      Num Γ (fun a => Image.bit ((B a).rows.isEmpty = true)) := by
  obtain ⟨_,_,_,he,hr⟩ := read_refine h
  obtain ⟨hl,hb,_⟩ := read_rect hr
  exact ⟨(Image.bit_isZero (fragment_count hl he)).congr
      (fun _ => by rw [List.length_eq_zero_iff]),
    (Image.bit_isZero (side_count hb)).congr
      (fun _ => by rw [List.length_eq_zero_iff,List.isEmpty_iff])⟩

end GI.RAM.First.Quartic.Restriction
