module

public import GIMachine.First.Quartic.Projection.Cyclic.Depth
public import GIMachine.First.Quartic.Projection.Cyclic.Load

@[expose] public section

/-!
# A visible size bound for the equality interpreter

Each active record contains at most two masks and a depth field in
addition to the stored cosets. The control bound counts these records.
The payload bound includes the initial pair word and then allows one
fresh comparison or merger per step.
-/

namespace GI.RAM.QuarticProjection.Cyclic

open Listed Formula

namespace Space

variable (M : Model)

theorem mask_length (I : M.SetOfSlots) : (mask I).length = M.q :=
  List.length_ofFn

theorem batch_bound (b : M.Batch) (h : b.depth ≤ M.q) :
    (M.batch b).length ≤ 5*(M.q+1) + 2*batchLoad M b := by
  simp only [Model.batch,batchLoad,List.length_append,Codec.nat_length,
    Driver.frame_length,mask_length]
  omega

theorem task_bound (t : M.Task) (h : depth M t ≤ M.q) :
    (Driver.frame (M.task t)).length ≤ 16*(M.q+1) + 4*taskLoad M t := by
  cases t with
  | test n I p =>
    change n ≤ M.q at h
    simp only [Model.task,taskLoad,List.length_cons,List.length_append,Codec.nat_length,
      Driver.frame_length,mask_length]
    omega
  | scan b =>
    have hb := batch_bound M b h
    simp only [Model.task,taskLoad,List.length_cons,Driver.frame_length]
    omega
  | value z =>
    simp only [Model.task,taskLoad,List.length_cons,Driver.frame_length]
    omega

theorem stack_bound (s : M.Stack) (h : bounded M s) :
    (M.stack s).length ≤ 16*(M.q+1)*s.length + 4*stackLoad M s := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons f s ih =>
    obtain ⟨k,b⟩ := f
    change b.depth ≤ M.q ∧ bounded M s at h
    have hb := batch_bound M b h.1
    have ht := ih h.2
    rw [M.stack_cons,List.length_cons,List.length_append,Driver.frame_length,
      List.length_cons,Nat.mul_succ _ s.length,stackLoad]
    omega

theorem encode_bound (x : M.State) (i : ℕ) (h : Control M x i) :
    (M.encode x).length ≤ 16*(M.q+1)*(i+1) + 4*load M x := by
  have a := task_bound M x.1 h.1
  have b := stack_bound M x.2 h.2.1
  have c := Nat.mul_le_mul_left (16*(M.q+1)) h.2.2
  rw [Model.encode,List.length_append,Nat.mul_succ _ i,load]
  omega

theorem traversal_bound (L : M.Leaf) (p : M.Pair) {B T i : ℕ} (hb : 2^M.q ≤ B) (hi : i ≤ T) :
    (M.encode ((M.move L)^[i] (M.initial p))).length ≤
      16*(M.q+1)*(T+1) + 4*((M.coset p).length + T*fresh M.n B) := by
  refine (encode_bound M _ i (control M L p i)).trans ?_
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ hi))
    (Nat.mul_le_mul_left _ ((load_bound M L p i hb).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)))

end Space

theorem size_bound {α : Type} {Γ : Context α} {B T : α → ℕ}
    (M : α → Model) (L : ∀ a, (M a).Leaf) (p : ∀ a, (M a).Pair)
    (hn : Num Γ (fun a => (M a).n)) (hq : Num Γ (fun a => (M a).q))
    (hb : Num Γ B) (hB : ∀ a, 2 ^ (M a).q ≤ B a)
    (hp : Word Γ (fun a => (M a).coset (p a))) (ht : Num Γ T) :
    ∃ C, Num Γ C ∧ ∀ a i, i ≤ T a →
      ((M a).encode (((M a).move (L a))^[i] ((M a).initial (p a)))).length ≤ C a := by
  have one := Num.const Γ 1
  have headers := ((Num.const Γ 16).mul (hq.add one)).mul (ht.add one)
  have data := hp.length.add (ht.mul (Space.fresh_num hn hb))
  exact ⟨_,headers.add ((Num.const Γ 4).mul data),fun a _ hi =>
    Space.traversal_bound (M a) (L a) (p a) (hB a) hi⟩

end GI.RAM.QuarticProjection.Cyclic
