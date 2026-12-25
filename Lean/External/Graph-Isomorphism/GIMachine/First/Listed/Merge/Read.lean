module

public import GIMachine.First.Listed.Merger
public import GIMachine.First.Wreath.Exchange

@[expose] public section

/-!
# Reading the first success and the list of successful branches

An absent answer is a single zero bit. The first successful answer is
therefore the first record left after removing the initial zeros. The
loop is bounded by the length header. The record parser handles the
subsequent variable-length entries, including absent entries.
-/

namespace GI.RAM.First.Listed.Merge

open GI.Faithful GI.Tables Formula Restrict

def advance (w : Bits) := if w.headD false then w else w.tail

def record (p : ℕ) (u : Bits) := before u (dropCell p u)

def first (p : ℕ) (w : Bits) := record p (advance^[field w 0] (afterFields w 1))

def entry (p : ℕ) (w : Bits) (i : ℕ) :=
  record p (vectorSuffix (dropCell p) w i)

def each (p : ℕ) (w : Bits) (f : Bits → Bits) :=
  (List.range (field w 0)).flatMap fun i => f (entry p w i)

variable {G : Type} [Group G] {d p : ℕ} (R : Numbered d p G) (zs : List (Answer G))

def tag (z : Answer G) := Meet.tag (z.map (GeneratorCoset.project R.action))

def stream :=
  (Payload.cosetCodec p).option.list.put (zs.map (fun z => z.map (GeneratorCoset.project R.action)))

theorem stream_eq : stream R zs = Codec.nat.put zs.length ++ zs.flatMap (tag R) := by
  unfold stream
  simp only [Codec.list,List.length_map,List.flatMap_map]
  rfl

theorem record_eq (z : Answer G) (tail : Bits) :
    record p (tag R z ++ tail) = tag R z := by
  have h := skips_cell p (z.map (GeneratorCoset.project R.action)) tail
  change dropCell p (tag R z ++ tail) = tail at h
  rw [record,h,before_append]

theorem entry_eq (i : Fin zs.length) : entry p (stream R zs) i.val = tag R (zs.get i) := by
  let v : Fin zs.length → Answer (Perm p) :=
    fun j => (zs.get j).map (GeneratorCoset.project R.action)
  have h := (skips_cell p).record v [] i
  rw [List.append_nil] at h
  have ev : List.ofFn v = zs.map (fun z => z.map (GeneratorCoset.project R.action)) := by
    change List.ofFn ((fun z : Answer G => z.map (GeneratorCoset.project R.action)) ∘ zs.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  change record p (vectorSuffix (dropCell p)
    ((Payload.cosetCodec p).option.list.put (List.ofFn v)) i.val) = _ at h
  rw [ev] at h
  exact h

theorem first_eq :
    first p (stream R zs) = match zs.filterMap id with
      | [] => []
      | a :: _ => Blocks.tagged R a := by
  rw [first,stream_eq,field_zero,after_one]
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.length_cons,List.flatMap_cons,List.filterMap_cons]
    cases z with
    | none =>
      rw [Function.iterate_succ_apply]
      exact ih
    | some a =>
      have e : advance (tag R (some a) ++ zs.flatMap (tag R)) =
          tag R (some a) ++ zs.flatMap (tag R) := rfl
      rw [Function.iterate_fixed e,record_eq]
      rfl

theorem each_eq (f : Bits → Bits) (hn : f [false] = []) :
    each p (stream R zs) f =
      (zs.filterMap id).flatMap (fun a => f (Blocks.tagged R a)) := by
  have count : field (stream R zs) 0 = zs.length := by rw [stream_eq,field_zero]
  rw [each,count,Meet.produce_list _ zs (fun z => f (tag R z)) (fun i => congrArg f (entry_eq R zs i))]
  clear count
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.flatMap_cons,ih,List.filterMap_cons]
    cases z with
    | none => rw [show tag R none = [false] from rfl,hn,List.nil_append]; rfl
    | some a => rfl

end GI.RAM.First.Listed.Merge
