module

public import GIMachine.Window.ProjectReply
public import GIReduce.Bound.Window.Scale

@[expose] public section

/-!
# Restoring the original intersection without inverse sifting

Before compression, the bit machine returns the complete intersection
on the original domain. It does not need the auxiliary lift data or
even the original list of generators. The only retained input is the
unary degree. The bound includes every lookup into the remaining data.
-/

namespace GI.RAM.Window.Projection

open GI.Faithful GI.Faithful.Window GI.Tables

variable {d : ℕ} (x : Input d)

theorem degree_bound : x.degree + 1 ≤ (task x).size := by
  change x.degree + 1 ≤ 16 + x.degree * x.degree
  have hh := Nat.le_self_pow (by decide : 2 ≠ 0) x.degree
  rw [sq] at hh
  omega

theorem packet_bound :
    bound x.degree ((task x).size^10) ((task x).size^4) ≤ (task x).size^21 := by
  have hs := (task x).small
  have h₂ : 2 ≤ (task x).size := by omega
  have h₁ : 1 ≤ (task x).size := by omega
  have hc := (show 200 ≤ 16^2 by decide).trans (Nat.pow_le_pow_left hs _)
  have hb : (task x).size^10 + 1 ≤ (task x).size^11 :=
    Size.plus h₂ le_rfl (Size.one h₁)
  have hm : (task x).size^4 + 1 ≤ (task x).size^5 :=
    Size.plus h₂ le_rfl (Size.one h₁)
  exact Size.mul (Size.mul (Size.mul hc (Nat.pow_le_pow_left (degree_bound x) 3)) hb) hm

theorem restore {r : (task x).Reply} (hr : (task x).Valid r) :
    ∃ t : x.Reply, (GeneratorCoset.interpret t).solutions = x.target ∧
      (∀ z, t = some z → z.generators.length ≤ 2*(task x).n*(2*(task x).n)) ∧
      ∀ s, s.reg 0 = (task x).respond r → s.reg 7 = ones x.degree → workspace s →
        RunsTo program s ((s.set 0 []).set 1 (x.encodeReply t)) ((task x).size^21) := by
  obtain ⟨t,ht,hs,hg⟩ := expanded x hr
  refine ⟨t,hs,hg,fun s h hd he => ?_⟩
  refine (project_reply (x.numberedReply t) s [] ((task x).size^10) ((task x).size^4)
    ?_ ?_ ?_ hd he).mono (packet_bound x)
  · rw [List.append_nil,ht]
    exact h
  · rw [h]
    exact (task x).response_size hr
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [GeneratorCoset.project,List.length_map]
    exact (hg a ha).trans (task x).count

theorem direct_bound {k : ℕ} (hd : 5 ≤ d) (hs : x.degree ≤ ceiling d k) :
    (task x).size^21 ≤ (Scales.mk d).W^(sizeExponent k * 21) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (size_power x hs hd) _

end GI.RAM.Window.Projection
