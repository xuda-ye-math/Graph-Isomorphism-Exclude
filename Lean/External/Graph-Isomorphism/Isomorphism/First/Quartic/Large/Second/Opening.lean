module

public import Isomorphism.First.Quartic.Large.Second.Layout

@[expose] public section

/-!
# Preparing and executing the top projection

Read the presentation size and the two wreath packets. Save the
unmodified short request before overwriting slot zero with the new
projection parameter and top packet.
-/

namespace GI.Quartic.Large.Whole

open GI.RAM GI.RAM.Formula
open GI.RAM.ShortRead.Second (question project read_question project_word)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch)
open GI.Graph.FirstPlans.Alternative.Promoted (held)

private structure Input where
  d : ℕ
  m : ℕ
  r : Faithful.Short d

private def packet (u : Input) := question u.m u.r

theorem opening (k : ℕ) :
    ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧ ∀ {d : ℕ} (n m : ℕ) (r : Faithful.Short d)
      (w : Bits) (N : ℕ), m ≤ N → r.measure ≤ N →
      Batch p (held (k := k) (d := d) n (question m r) w)
        (extra n (project (max m r.measure) r.topQuestion) w r.encode) (b N) := by
  have src := First.Restrict.input packet
  have hr := (read_question (m := Input.m) (r := Input.r) src).2
  have ht := project_word (m := Input.m) (r := Input.r) src
  obtain ⟨p,f,hf,hp⟩ := hr.assign (fun _ => 0) (base := 33+k) (dst := 32+k)
    (fun _ => by omega) (by omega)
  obtain ⟨q,g,hg,hq⟩ := ht.assign (fun _ => 0) (base := 33+k) (dst := 0)
    (fun _ => by omega) (by omega)
  have h : Poly (fun n => 2*n+1) := ((Poly.const 2).mul Poly.input).add (Poly.const 1)
  refine ⟨.seq p q,_,((Poly.const 1).add (hf.comp h)).add (hg.comp h),?_⟩
  intro d n m r w N hm hr a
  have hl : (question m r).length ≤ 2*N+1 := by
    rw [question,List.length_append,Codec.nat_length]
    change 16 + r.encode.length ≤ N at hr
    omega
  let v := question m r
  have e₁ := hp (held n v w a) ⟨d,m,r⟩ (2*N+1)
    (fun _ => held_zero a n v w) (fun _ => hl)
    (by rw [held_free a n v w _ (.inr le_rfl)]; exact Nat.zero_le _)
    (fun i hi => held_free a n v w i (.inr (by omega)))
  have e₂ := hq (extra n v w r.encode a) ⟨d,m,r⟩ (2*N+1)
    (fun _ => extra_zero a n v w _) (fun _ => hl)
    (by rw [extra_zero]; exact hl)
    (fun i hi => extra_free a n v w _ i (.inr hi))
  rw [extra_slot] at e₂
  exact e₁.seq e₂

variable {k d : ℕ} {c : Faithful.Ordinary.Rules} {P : Projections c} (B : TopProgram k P)

theorem projection (hd : 5 ≤ d) (n N : ℕ) (r : Faithful.Short d)
    (h : Faithful.SmallIndex c.index N r.topQuestion) (w : Bits) :
    let z := (P d hd).solve N r.topQuestion h
    Batch B.code (extra (k := k) (d := d) n (project N r.topQuestion) w r.encode)
      (extra n (r.topReply z.1) w r.encode) (B.A*(N+2+d+z.2)^B.b) := by
  intro z a
  have he := B.run d hd N r.topQuestion h (extra n [] w r.encode a)
    (extra_degree a n [] w _) (extra_free a n [] w _)
  dsimp only at he
  rw [extra_slot,extra_slot] at he
  exact he

end GI.Quartic.Large.Whole
