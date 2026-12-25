module

public import GIMachine.First.Quartic.Projection.Listed.Run
public import GIMachine.First.Quartic.Projection.Cyclic.Stack
public import GIMachine.Graph.Rooted.Formula.Iterate
public import Isomorphism.First.Quartic.Projection.Listed.Dispatch
public import Isomorphism.First.Quartic.Projection.Cyclic.Filter

@[expose] public section

/-!
# A bounded equality traversal

The loop uses five ticks per possible visit. Every tick reads the
current state, performs at most one singleton comparison, and writes
the next state. A completed root is stationary, so the visible bound
on the number of visits need not be attained.
-/

namespace GI.RAM.QuarticProjection.Listed

open Formula GI.Position GI.Position.Equalizer GI.Faithful

variable {α : Type} {Γ : Context α} (M : α → Model)
    (L : ∀ a, (M a).Leaf) (p : ∀ a, (M a).Pair)

theorem move_word (x : ∀ a, (M a).State) (V : Custom Γ M L)
    (h : Word Γ (fun a => (M a).encode (x a))) :
    Word Γ (fun a => (M a).encode ((M a).move (L a) (x a))) := by
  have hw := forward M L x V.data h
  refine Parts.top hw ?_ ?_
  · intro β e he
    have req (b : β) : ∃ i p, (M (e b)).request (x (e b)) = some (i,p) := by
      specialize he b
      rw [Model.forward] at he
      cases hq : (M (e b)).request (x (e b)) with
      | none => rw [hq] at he; contradiction
      | some z => exact ⟨z.1,z.2,rfl⟩
    choose i v hv using req
    have read : Word (Γ.reindex e) (fun b => Driver.frame ((M (e b)).stack (x (e b)).2) ++
        (Codec.nat.put (i b).val ++ (M (e b)).coset (v b))) := by
      refine ((hw.reindex e).drop (Num.const _ 1)).congr ?_
      intro b
      dsimp only [Function.comp_apply]
      rw [Model.forward,hv]
      rfl
    obtain ⟨hs,rest⟩ := Spread.unframe _ _ read
    obtain ⟨hi,hv'⟩ := Spread.read _ _ rest
    have ans := V.leaf (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩ i v hi hv'
    refine (resume (fun b => M (e b)) (fun b => (x (e b)).2)
      (fun b => L (e b) (i b) (v b)) (V.hn.reindex e) (Parts.frame hs ans)).congr ?_
    intro b
    rw [Model.move_request _ _ _ _ _ (hv b)]
  intro β e he
  refine ((hw.reindex e).drop (Num.const _ 1)).congr ?_
  intro b
  specialize he b
  dsimp only [Function.comp_apply]
  rw [Model.forward] at he ⊢
  cases hq : (M (e b)).request (x (e b)) with
  | none => rfl
  | some z => rw [hq] at he; contradiction

theorem initial_word (hq : Num Γ (fun a => (M a).q))
    (hp : Word Γ (fun a => (M a).coset (p a))) :
    Word Γ (fun a => (M a).encode ((M a).initial (p a))) :=
  Parts.frame (Parts.test M _ (fun _ => Finset.univ) p hq (Spread.full hq) hp)
    (Word.const Γ [])

theorem answer_word (z : ∀ a, Option (M a).Pair)
    (h : Word Γ (fun a => (M a).encode (.value (z a),[]))) :
    Word Γ (fun a => (M a).answer (z a)) :=
  (Parts.read M (fun a => (.value (z a),[])) h).1.drop (Num.const _ 1)

theorem custom_word (V : Custom Γ M L)
    (hp : Word Γ (fun a => (M a).coset (p a)))
    (hv : ∀ a, ((M a).custom (L a) (p a)).visits ≤ 2^(6*(M a).q)) :
    Word Γ (fun a => (M a).answer ((M a).custom (L a) (p a)).answer) := by
  obtain ⟨B,hb,hB⟩ := V.hc
  let T := fun a => 5 * B a ^ 6
  have hT : Num Γ T := by
    have h₂ := hb.mul hb
    refine ((Num.const Γ 5).mul ((h₂.mul h₂).mul h₂)).congr ?_
    intro a
    unfold T
    rw [show (6 : ℕ) = (2+2)+2 from rfl,pow_add,pow_add,pow_two]
  let v := fun a i => (M a).encode (((M a).move (L a))^[i] ((M a).initial (p a)))
  obtain ⟨C,hC,small⟩ := Cyclic.size_bound M L p V.hn V.hq hb hB hp hT
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have step : Word Δ (fun z => v z.1 (z.2+1)) := by
    have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
    have hu : Word Δ (fun z => v z.1 z.2) := Word.input Δ none
    refine (move_word (Γ := Δ) (fun z => M z.1) (fun z => L z.1)
      (fun z => ((M z.1).move (L z.1))^[z.2] ((M z.1).initial (p z.1)))
      (V.weaken inc) hu).congr ?_
    intro z
    unfold v
    rw [Function.iterate_succ_apply']
  apply answer_word M (fun a => ((M a).custom (L a) (p a)).answer)
  refine (Word.iterate (v := v) (initial_word M p V.hq hp) hT step hC small).congr ?_
  intro a
  have bound : 5*((M a).custom (L a) (p a)).visits ≤ T a := by
    unfold T
    apply Nat.mul_le_mul_left
    apply (hv a).trans
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (hB a) _
  exact congrArg (M a).encode ((M a).run_steps (L a) (p a) (T a) bound)

theorem compute_word (V : Visible Γ M)
    (hp : Word Γ (fun a => (M a).coset (p a))) :
    Word Γ (fun a => (M a).answer ((M a).run (p a)).answer) := by
  have visits (a : α) : ((M a).custom (M a).single (p a)).visits ≤ 2^(6*(M a).q) := by
    rw [Model.custom_single]
    have h := (compute_spec (M a).R (Positions.numbers (M a).q) (member (M a).R)
      (member_spec (M a).R) (M a).q Finset.univ (by simp)).2 (p a) (root_ready _ _)
    rwa [Finset.card_univ,Fintype.card_fin] at h
  exact (custom_word M _ p V.custom hp visits).congr fun a => by rw [Model.custom_single]

theorem filter_word (r : ∀ a, Report ((M a).S × (M a).S)) (V : Visible Γ M)
    (hr : Word Γ (fun a => (M a).answer (r a).answer)) :
    Word Γ (fun a => (M a).answer
      (Positions.filterPairs (M a).R (Positions.numbers (M a).q) (r a)).answer) :=
  Cyclic.filterPairs M r V.hn hr
    (compute_word M _ V (Cyclic.argument_word M r V.hn hr))

end GI.RAM.QuarticProjection.Listed
