module

public import Isomorphism.First.Quartic.First.Linear.Local
public import Isomorphism.First.Quartic.First.Replay.Compile

@[expose] public section

/-!
# The linear prefix as a replay program

This compilation is uniform in the domain of frames at entry. All
subsequent turns in a hard frame use the original domain certificate.
-/

noncomputable section

namespace GI.Quartic.Large.Linear

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary Replay

variable {k e : ℕ} {c : Rules} {S : Family c} {E : Domain}
    (p : Probe k c e E) (a : Positive k c e E) (r : Residual k S E)

def code := dispatch k p.code a.code r.code

theorem replay_run (d : ℕ) (hd : 5 ≤ d) (j : Internal d) (F : Frame j)
    (he : F.Exact) (hE : E F) (hc : j.Compact) (g : Answers F (c.withLinear e))
    (hg : ∀ z : F.Request (c.withLinear e), z.val.Good (g z)) :
    let root := ((S d hd).lower e).expand j F he
    ∀ v q, Reached g root v q → ∀ s : State, Ports (6+k) s → s.reg 26 = Codec.nat.put d →
      RunsTo (code p a r) (s.set 0 v) (s.set 0 (event q))
        (coefficient p a r * (2+d+root.localCost g+v.length)^exponent p a r) := by
  intro root v q hq s hs hd'
  let t := 2+d+root.localCost g+v.length
  let u := 2+d+fee F hd e+(shortWord F).length
  have hv := visit_of_reached hq
  have hx : History (shortWord F) v := history hv .initial
  have hu : u ≤ t := by
    have h₁ := hx.length
    have h₂ : fee F hd e ≤ root.localCost g := fee_le hd he (S d hd) e g
    unfold t u
    omega
  have ht : 1 ≤ t := by unfold t; omega
  have hp := p.at_history hd he hE hc s hs hd' v
  dsimp only at hp
  have emit (b : Bits) (hi : v = start F) (hb : event q = b)
      (ho : output F hd c e = false :: b) :
      RunsTo (code p a r) (s.set 0 v) (s.set 0 (event q))
        (coefficient p a r * t^exponent p a r) := by
    rw [ho,hi] at hp
    rw [hi,hb]
    apply (initial_run hs hp).mono
    apply le_trans _ (price p a r ht hu le_rfl le_rfl)
    have hl : (false :: shortWord F).length ≤ t := by
      change (start F).length ≤ t
      rw [← hi]
      unfold t
      omega
    unfold u
    omega
  cases hh : (j.tryLinear hd e).1 with
  | some b =>
    obtain ⟨hi,hb⟩ := (terminal e g hd he (S d hd) b hh).mp hv
    exact emit _ hi hb (by simp only [output,hh])
  | none =>
    by_cases h : F.Fits hd c
    · have ho : output F hd c e = false :: target F hd := by
        simp only [output,hh,mark,ite_eq_left h]
      let z : F.Request (c.withLinear e) := ⟨(F.question hd).pureTop,c.accept e j F h⟩
      rcases (single e g hd he (S d hd) hh h).mp hv with ⟨hi,hb⟩ | ⟨hi,hb⟩
      · exact emit _ hi hb ho
      let y : (F.question hd).pureTop.Reply := g z
      let b := (F.question hd).pureTop.wireReply y
      let w := 2+d+(F.process hd e y).2+(shortWord F).length+b.length
      change v = record b (false :: shortWord F) at hi
      have hw : w ≤ t := by
        have h₁ : (F.process hd e y).2 ≤ root.localCost g := answer_le hd he (S d hd) e g hh h
        unfold w t
        rw [hi,record_length,List.length_cons]
        omega
      have ha := a.branch hd he hE hc hh h y (hg z) s hs hd'
      rw [ho,hi] at hp
      change RunsTo _ _ _ (coefficient p a r * t^exponent p a r)
      rw [hi,hb]
      apply (answer_run hs hp ha).mono
      apply le_trans _ (price p a r ht hu hw le_rfl)
      unfold u w
      have hl : (record b (false :: shortWord F)).length ≤ t := by
        rw [← hi]
        unfold t
        omega
      have hl' : (shortWord F).length ≤ t := by unfold u at hu; omega
      unfold b at *
      omega
    · rw [output,hh,mark,ite_eq_right h] at hp
      let H : F.Hard hd c := ⟨j.obstructed hd hh,h⟩
      let f := narrow e g
      let z := 2+d+((S d hd).expand j F he H).localCost f+v.length
      have hz : z ≤ t := by
        have h₁ : ((S d hd).expand j F he H).localCost f ≤ root.localCost g :=
          residual_le hd he (S d hd) e g hh h
        unfold z t
        omega
      have hr := r.run d hd j F he hE hc H f (fun i => hg (c.widen e j F i)) v (event q)
        ((hard e g hd he (S d hd) hh h).mp hv) s hs hd'
      apply (hard_run hs hx hp hr).mono
      apply le_trans _ (price p a r ht hu le_rfl hz)
      have hl : v.length ≤ t := by unfold t; omega
      change 32*v.length+16+p.A*u^p.b+r.A*z^r.b ≤ _
      omega

def unrestricted : Domain := fun _ => True

def replay (P : Probe k c e unrestricted) (A : Positive k c e unrestricted)
    (R : Residual k S unrestricted) : Replay k (fun d hd => (S d hd).lower e) where
  code := code P A R
  A := coefficient P A R
  b := exponent P A R
  run d hd j F he := replay_run P A R d hd j F he trivial

end GI.Quartic.Large.Linear
