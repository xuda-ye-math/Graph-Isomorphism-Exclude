module

public import GIMachine.Graph.Rooted.Formula.Tabulate

@[expose] public section

/-!
# Word programs with an external time estimate

The estimate B is used only in the proof. It never occupies a port. Every
program restores zero bit memory and all registers except the destination.
A loop body can therefore invoke a clean witness program arbitrarily often.
-/

namespace GI.RAM.Recovery
open Formula GraphControl

variable {α : Type} {Γ : Context α} {B : α → ℕ} {f g : α → Bits}

def Paid (Γ : Context α) (B : α → ℕ) (f : α → Bits) : Prop :=
  ∀ L : Layout Γ, ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧
    ∀ (s : State) (x : α) (t : ℕ), Ready L s x t → B x ≤ t → s.mem = (fun _ => false) →
      RunsTo p s (s.set L.dst (f x ++ s.reg L.dst)) (b t)

theorem paid (B : α → ℕ) (h : Word Γ f) : Paid Γ B f := by
  intro L
  obtain ⟨p,b,hb,run⟩ := h L
  exact ⟨p,b,hb,fun s x t a _ _ => run s x t a⟩

namespace Paid

theorem congr (h : Paid Γ B f) (e : ∀ x, f x = g x) : Paid Γ B g := funext e ▸ h

theorem append (hf : Paid Γ B f) (hg : Paid Γ B g) : Paid Γ B (fun x => f x ++ g x) := by
  intro L
  obtain ⟨p,b,hb,left⟩ := hf L
  obtain ⟨q,c,hc,right⟩ := hg L
  refine ⟨.seq q p, _, ((Poly.const 1).add hc).add hb, ?_⟩
  intro s x t a le mem
  have e := (right s x t a le mem).seq (left _ x t (a.dst _) le mem)
  rw [State.set_here,State.set_set,← List.append_assoc] at e
  exact e

theorem stage (hf : Word Γ f)
    (finish : ∀ L : Layout Γ, ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧
      ∀ (s : State) (x : α) (t : ℕ), Ready L s x t → B x ≤ t → s.mem = (fun _ => false) →
        (f x).length ≤ t →
        RunsTo p (s.set L.base (f x)) (s.set L.dst (g x ++ s.reg L.dst)) (b t)) :
    Paid Γ B g := by
  intro L
  obtain ⟨p,b,hb,run⟩ := hf.temp L
  obtain ⟨q,c,hc,done⟩ := finish L
  refine ⟨.seq p q, _, ((Poly.const 1).add hb).add (hc.comp (Poly.input.add hb)),?_⟩
  intro s x t a le mem
  obtain ⟨r,lt⟩ := run s x t a
  exact r.seq (done s x (t+b t) (a.mono (by omega)) (by omega) mem (by omega))

theorem tabulateFin {n : α → ℕ} (hn : Num Γ n) {f : (x : α) → Fin (n x) → Bits}
    (hf : Paid (Γ.bindFin n) (fun z => B z.1) (fun z => f z.1 z.2)) :
    Paid Γ B (fun x => (List.ofFn (f x)).flatten) := by
  apply stage hn.ones
  intro L
  let M : Layout (Γ.bindFin n) := {
    reg := fun i => match i with | none => L.base | some j => L.reg j
    dst := L.dst
    base := L.base+1
    below := by
      rintro (_ | i)
      · exact Nat.lt_succ_self _
      · exact (L.below i).trans (Nat.lt_succ_self _)
    output := L.output.trans (Nat.lt_succ_self _)
    apart := by
      rintro (_ | i)
      · exact L.output.ne'
      · exact L.apart i }
  obtain ⟨p, b, hb, run⟩ := hf M
  refine ⟨collectWords L.base p, _, (Poly.input.mul (hb.add (Poly.const 3))).add (Poly.const 1), ?_⟩
  intro s x t a cap mem le
  rw [ones_length] at le
  have body : Writes s L.base L.dst p (f x) (b t) := by
    intro i tail
    let r := (s.set L.dst tail).set L.base (ones (i.val+1))
    have ready : Ready M r ⟨x,i⟩ t := by
      refine ⟨?_, ?_, ((a.dst tail).next _).free⟩
      · rintro (_ | j)
        · exact State.set_here ..
        · exact ((a.dst tail).next _).read j
      · rintro (_ | j)
        · change (ones (i.val+1)).length ≤ t
          rw [ones_length]
          exact i.isLt.trans_le le
        · exact a.bound j
    have e := run _ _ _ ready cap mem
    change RunsTo p r (r.set L.dst (f x i ++ r.reg L.dst)) (b t) at e
    unfold r at e
    rw [State.set_other _ L.output.ne, State.set_here, State.swap_set _ L.output.ne',
      State.set_set] at e
    exact e
  have result := collectWords_run body (a.free _ le_rfl) L.output.ne' (n x) le_rfl (s.reg L.dst)
  rw [State.set_id] at result
  exact result.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)

end Paid
end GI.RAM.Recovery
