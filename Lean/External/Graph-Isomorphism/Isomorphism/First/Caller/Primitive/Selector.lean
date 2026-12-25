module

public import Isomorphism.First.Caller.Primitive.Size

@[expose] public section

/-!
# Routing the adjusted table by its first normal factor

The selector keeps the original adjusted packet intact while the copy
is projected to its permutation image. After the threshold search and
the commutativity test the tag and the first generators are attached
before the original packet. Every other register is restored.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive

open GI.RAM GI.Tables
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p a : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (deg : ℕ) (J : FinderRoutine)

def slot (deg : ℕ) := 30+(deg+13)

def inspect :=
  Program.seq (First.Cap.program 13 (slot deg+30))
    (.seq (J.program (slot deg+30)) (abelianRoutine.program (slot deg+30)))

def selector :=
  Program.seq (copy 0 1 2)
    (.seq (First.relocate 1 (slot deg) (imageRoutine.program (slot deg+30)))
      (.seq (First.Cap.Header.build deg).code
        (.seq (First.relocate 1 (slot deg) (inspect deg J)) First.Cap.attach)))

def power := max 1 (max imageRoutine.b (max (First.Cap.Header.build deg).b
  (max (First.Cap.exponent 13) (max J.b abelianRoutine.b))))

def rate := 50 + imageRoutine.A + (First.Cap.Header.build deg).A +
  First.Cap.coefficient 13 + J.A (slot deg+30) + abelianRoutine.A

def inspectRate :=
  2 + First.Cap.coefficient 13 + J.A (slot deg+30) + abelianRoutine.A

variable (r : Rates) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut.{0} d a)
    (x : Tables.Residual R t 10)

def picked := ((Fixed.Prefix.engine r hd aut).first.choose (Fixed.task x).image).1

def tagged := abelianBit (picked r hd aut x) :: firstData (picked r hd aut x)

def output := abelianBit (picked r hd aut x) ::
  factorInput (Fixed.task x) (picked r hd aut x) x.restricted

theorem inspect_run (s : State) (hl : First.low s) (hh : First.high (slot deg+30) s) :
    RunsTo (inspect deg J) (s.set 0 (header x).query) (s.set 0 (tagged r hd aut x))
      (inspectRate deg J * ((span R t)^28)^power deg J) := by
  let N := (span R t)^28
  have h₀ := minimum R t
  have hn : 0 < N := Nat.pow_pos (by omega)
  have hi : First.high (slot deg+30) (s.set 0 (header x).query) := by
    intro i he
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hh i he
  have hp := (First.Cap.run 13 _ (header x) _ hi (State.set_here ..)
    (hl 2 (by decide)) (hl 3 (by decide)) (hl 4 (by decide)) (header_size x)).mono
    (Orbits.scale le_rfl hn (show First.Cap.exponent 13 ≤ power deg J by unfold power; omega))
  rw [State.set_set] at hp
  have hj := (J.run _ r hd aut (Fixed.task x).image s hl hh).mono
    (Orbits.scale (threshold_size x) hn (show J.b ≤ power deg J by unfold power; omega))
  have ha := (abelianRoutine.run _ (picked r hd aut x) s hh).mono
    (Orbits.scale (first_size x (picked r hd aut x)) hn
      (show abelianRoutine.b ≤ power deg J by unfold power; omega))
  refine (hp.seq (hj.seq ha)).mono ?_
  have he : 0 < N^power deg J := Nat.pow_pos hn
  simp only [inspectRate,Nat.add_mul,N] at he ⊢
  omega

theorem selector_run (hx : x.Valid) (s : State) (hs : (localPort (deg+13)).prepared d s)
    (ht : s.reg (30+deg) = (t.packet R).encode) (hi : s.reg 0 = adjustOutput x) :
    RunsTo (selector deg J) s (s.set 0 (output r hd aut x))
      (rate deg J * ((span R t)^28)^power deg J) := by
  let N := (span R t)^28
  have h₀ := minimum R t
  have hn : 0 < N := Nat.pow_pos (by omega)
  have h₁ := hs.1 1 (.inl (by decide))
  have h₂ := hs.1 2 (.inl (by decide))
  have he (v : Bits) (i : ℕ) (hi : slot deg ≤ i) : (s.set 1 v).reg i = [] := by
    rw [State.set_other _ (show i ≠ 1 by unfold slot at hi; omega)]
    exact hs.1 i (.inr hi)
  have hc := (copy_exec s (show 0 ≠ 1 by decide) (show 0 ≠ 2 by decide) (by decide) h₂).within
  rw [hi,h₁,List.append_nil] at hc
  have hx' := adjust_size x hx
  have hp := (First.relocate_run 1 (slot deg) _ _ _ _
    (imageRoutine.run (slot deg+30) (Fixed.task x) x.restricted)
    (s.set 1 (adjustOutput x)) (State.set_here ..) (he _) (by unfold slot; omega)).mono
    (Orbits.scale hx' hn (show imageRoutine.b ≤ power deg J by unfold power; omega))
  rw [State.set_set] at hp
  have hq : (header x).query.length+1 ≤ N := by have := header_size x; unfold N; omega
  have hb := ((First.Cap.Header.build deg).run d (t.packet R).encode
    (imageData (Fixed.task x).image) _ (he _) hs.2
    (by rw [State.set_other _ (show 30+deg ≠ 1 by omega),ht]) (State.set_here ..)).mono
    (Orbits.scale hq hn (show (First.Cap.Header.build deg).b ≤ power deg J by unfold power; omega))
  rw [State.set_set] at hb
  have hj := First.relocate_run 1 (slot deg) _ _ _ _ (inspect_run deg J r hd aut x)
    (s.set 1 (header x).query) (State.set_here ..) (he _) (by unfold slot; omega)
  rw [State.set_set] at hj
  have ha := First.Cap.attach_run s (tagged r hd aut x) h₁ h₂
  rw [hi] at ha
  refine (hc.seq (hp.seq (hb.seq (hj.seq ha)))).mono ?_
  have hs' : (tagged r hd aut x).length ≤ N := by
    rw [tagged,List.length_cons]
    exact (Nat.le_succ _).trans (first_size x _)
  have hm : N ≤ N^power deg J := Nat.le_self_pow (by unfold power; omega) _
  simp only [rate,inspectRate,Nat.add_mul,N] at hm ⊢
  omega

end GI.Graph.FirstPlans.Frame.Layers.Primitive
