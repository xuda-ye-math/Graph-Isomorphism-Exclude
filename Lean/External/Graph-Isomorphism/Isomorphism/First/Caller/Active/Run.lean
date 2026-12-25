module

public import Isomorphism.First.Caller.Active.Base

@[expose] public section

/-!
# Composing uniform local executions

All terms in the dialogue use the same numbered ambient group and
the same oracle. A bound on the incoming data and the enlarged wreath
degree controls intermediate answers by register growth. The amount
of private register space is chosen before the instance is supplied.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Labels GI.RAM.Formula GI.Tables

universe u v

def Run {ι : Type u} (B : ι → Base) (x y : ι → Bits) (log : ∀ i, List (B i).Request) : Prop :=
  ∃ width, ∀ deg k : ℕ, deg + width ≤ k →
    ∃ (code : Block) (fee : ℕ → ℕ), Poly fee ∧
      ∀ (i : ι) (n : ℕ), (B i).N ≤ n → (x i).length ≤ n → ∀ s,
        (localPort deg).prepared (B i).d s →
        LocalRun (port k (B i).W (B i).f) code (s.set 0 (x i)) (s.set 0 (y i))
          (log i) (fee n)

namespace Run

variable {ι : Type u} {κ : Type v} {B : ι → Base} {x y z : ι → Bits}
    {l m : ∀ i, List (B i).Request}

theorem pull (h : Run B x y l) (p : κ → ι) :
    Run (fun i => B (p i)) (fun i => x (p i)) (fun i => y (p i)) (fun i => l (p i)) := by
  obtain ⟨w,h⟩ := h
  refine ⟨w,fun deg k hk => ?_⟩
  obtain ⟨a,b,hb,run⟩ := h deg k hk
  exact ⟨a,b,hb,fun i => run (p i)⟩

theorem congr {u v : ι → Bits} (h : Run B x y l)
    (hx : ∀ i, x i = u i) (hy : ∀ i, y i = v i) (hl : ∀ i, l i = m i) :
    Run B u v m := by
  rw [← funext hx,← funext hy,← funext hl]
  exact h

theorem basic (h : Transform x y) : Run B x y (fun _ => []) := by
  obtain ⟨P,A,b,run⟩ := h.program
  refine ⟨0,fun deg _ _ => ⟨.basic (P deg),fun n => A*(n+1)^b,⟨A,b,fun _ => le_rfl⟩,?_⟩⟩
  intro i n _ hx s hs
  exact LocalRun.basic ((run deg i s (fun j hj => hs.1 j (.inr hj))).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hx _) _)))

theorem seq (h : Run B x y l) (g : Run B y z m) :
    Run B x z (fun i => l i ++ m i) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,g⟩ := g
  refine ⟨max u v,fun deg k hk => ?_⟩
  obtain ⟨a,b,hb,r⟩ := h deg k (by omega)
  obtain ⟨c,e,he,t⟩ := g deg k (by omega)
  let bound (n : ℕ) := n + n ^ 7 + b n
  have hp : Poly bound := (Poly.input.add (First.Stage.power Poly.input 7)).add hb
  refine ⟨.seq a c,_,((Poly.const 1).add hb).add (he.comp hp),?_⟩
  intro i n hn hx s hs
  have pre := r i n hn hx s hs
  obtain ⟨m,run,hm⟩ := pre
  have size := (B i).growth run
  rw [State.set_here,State.set_here] at size
  have := Nat.pow_le_pow_left hn 7
  have post := t i (bound n) (by unfold bound; omega) (by unfold bound; omega) s hs
  exact LocalRun.seq (n := b n) ⟨m,run,hm⟩ post

theorem before (h : Run B x y l) (g : Transform y z) : Run B x z l := by
  simpa only [List.append_nil] using h.seq (basic g)

theorem after (h : Run B y z l) (g : Transform x y) : Run B x z l :=
  (basic g).seq h

theorem degree (B : ι → Base) (x : ι → Bits) :
    Run B x (fun i => Codec.nat.put (B i).d ++ x i) (fun _ => []) := by
  refine ⟨0,fun deg _ _ => ⟨.basic (copy 26 0 (30+deg)),_,
    ((Poly.const 13).mul Poly.input).add (Poly.const 3),?_⟩⟩
  intro i n hn _ s hs
  have run := copy_exec (s.set 0 (x i)) (show 26 ≠ 0 by decide)
    (show 26 ≠ 30+deg by omega) (by omega)
    (by rw [State.set_other _ (by omega)]; exact hs.1 _ (.inr le_rfl))
  have hd : s.reg 26 = Codec.nat.put (B i).d := hs.2
  rw [State.set_here,State.set_other _ (show 26 ≠ 0 by decide),hd,State.set_set,
    Codec.nat_length] at run
  have := (B i).room
  exact LocalRun.basic (run.within.mono (by omega))

theorem call (B : ι → Base) (q : ∀ i, (B i).Request)
    (he : ∀ i, (q i).val.extra = noExtra (B i).d) :
    Run B (fun i => (q i).val.problem.raw (addAuxiliary (B i).W (q i).val.extra))
      (fun i => (q i).val.problem.response (addAuxiliary (B i).W (q i).val.extra)
        ((B i).f (q i))) (fun i => [q i]) := by
  refine ⟨1,fun _ _ hk => ⟨.call,_,Poly.const 0,?_⟩⟩
  intro i n _ _ s hs
  refine ⟨0,.call ⟨he i,local_ready hk ?_,State.set_here ..,?_⟩,le_rfl⟩
  · refine ⟨fun j hj => ?_,?_⟩
    · rw [State.set_other _ (show j ≠ 0 by omega)]
      exact hs.1 j hj
    · exact hs.2
  · rw [State.set_set]

end Run

end GI.Graph.FirstPlans.Frame.Layers.Active
