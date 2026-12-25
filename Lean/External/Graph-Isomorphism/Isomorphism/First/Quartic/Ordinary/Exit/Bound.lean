module

public import Isomorphism.First.Quartic.Ordinary.Exit.Size
public import Isomorphism.First.Quartic.Ordinary.Startup.Charge

@[expose] public section

/-!
# The physical sizes at an ordinary exit

The actual fee pays the terminal capacity. This covers the measured
quotient before adding the auxiliary action. The auxiliary degree is
zero and there is only one block, so the reply uses at most the
original degree plus two points.
-/

namespace GI.Quartic.Large.Linear.Engine.Exit

open GI.Faithful GI.Faithful.Ordinary GI.Tables

variable (x : Sample) (F : Frame x.j) {e N measure : ℕ}

theorem degree (he : F.actualFee x.hd e 0 ≤ N) : x.j.degree+1+2 ≤ N :=
  x.t.degree_le.trans ((Layer.large x.t le_rfl).trans
    ((Startup.actual_capacity x e F 0).trans he))

theorem bounds (hc : x.j.Compact) (hn : 2 ≤ N) (hm : measure ≤ N)
    (he : F.actualFee x.hd e 0 ≤ N) :
    x.j.measure ≤ N^5 ∧ (Codec.nat.put measure ++ shortWord F).length ≤ N^32 ∧
    (Scales.mk x.d).F ≤ N := by
  have hd := degree x F he
  have hj := (x.j.compressed_size hc).trans
    (Nat.pow_le_pow_left (show x.j.degree+2 ≤ N by omega) 5)
  have hs : (shortWord F).length ≤ N^30 :=
    (shortWord_bound F).trans ((Nat.pow_le_pow_left hj _).trans_eq (pow_mul _ 5 6).symm)
  refine ⟨hj,?_,(Startup.actual_le x e F 0).trans he⟩
  rw [List.length_append,Codec.nat_length]
  have hp := Size.add hn (Size.one hm) (Size.one (show 1 ≤ N by omega))
  exact Size.up hn (Size.plus hn hp hs) (by decide)

theorem raised (he : F.actualFee x.hd e 0 ≤ N) :
    (F.question x.hd).pureTop.measure ≤ N^14 := by
  have hb := (Layer.base x.t le_rfl).trans ((Startup.actual_capacity x e F 0).trans he)
  have hq : (F.question x.hd).measure ≤ N :=
    (x.t.segment_measure _ (F.route x.hd).ascending).trans hb
  exact (F.question x.hd).pure_length.trans (Nat.pow_le_pow_left hq _)

private theorem wire {d : ℕ} (q : Short d) (hn : 2 ≤ N)
    (hd : q.sourceDegree+1 ≤ N) (hm : q.measure ≤ N^14)
    (r : q.Reply) (hr : q.Good r) : (q.wireReply r).length ≤ N^117 := by
  cases r with
  | none => exact Nat.one_le_pow _ _ (by omega)
  | some a =>
    let b := a.project q.onSource
    have ha : b.generators.length ≤ N^112 := by
      change (a.generators.map q.onSource).length ≤ _
      rw [List.length_map]
      exact (hr.2 a rfl).trans ((Nat.pow_le_pow_left hm _).trans_eq (pow_mul _ 14 8).symm)
    have hl := Size.list (Codec.permutation q.sourceDegree) b.generators hn ha
      (by decide : 1 ≤ 2) (fun g _ => Size.permutation hd g)
    have hp := Size.permutation hd b.rep
    change (true :: ((Codec.permutation q.sourceDegree).list.put b.generators ++
      (Codec.permutation q.sourceDegree).put b.rep)).length ≤ _
    rw [List.length_cons,List.length_append]
    exact Size.plus hn (Size.plus hn hl hp) (Size.one (show 1 ≤ N by omega))

theorem reply (hn : 2 ≤ N) (he : F.actualFee x.hd e 0 ≤ N)
    (r : (F.question x.hd).pureTop.Reply) (hr : (F.question x.hd).pureTop.Good r) :
    ((F.question x.hd).pureTop.wireReply r).length ≤ N^117 := by
  refine wire _ hn ?_ (raised x F he) r hr
  have hd := degree x F he
  change 1+1*x.j.degree+(1+1*0)+1 ≤ N
  omega

theorem reply_size (hn : 2 ≤ N) (hj : x.j.measure ≤ N)
    (r : (F.question x.hd).pureTop.Reply) (hr : (F.question x.hd).pureTop.Good r) :
    ((F.question x.hd).pureTop.wireReply r).length ≤ N^39546 := by
  have hl := (x.j.single_size x.hd).trans (Nat.pow_le_pow_left hj _)
  have hd : x.j.degree+1+2 ≤ N^338 :=
    Size.up hn (x.t.degree_le.trans hl) (by decide)
  have hp : (F.question x.hd).pureTop.measure ≤ (N^338)^14 := by
    rw [← pow_mul,show 338*14 = packetExponent from rfl]
    exact (F.question_length x.hd).trans (Nat.pow_le_pow_left hj packetExponent)
  have hb : 2 ≤ N^338 := hn.trans (Size.up hn (Size.one le_rfl) (by decide))
  rw [show 39546 = 338*117 from rfl,pow_mul]
  refine wire _ hb ?_ hp r hr
  change 1+1*x.j.degree+(1+1*0)+1 ≤ N^338
  omega

end GI.Quartic.Large.Linear.Engine.Exit

