import LeanExport.IndexSet
import Std.Data.HashMap

/-!
Tests `LeanExport.IndexSet` against a `Std.HashMap α Nat` updated with `m.insert x m.size`: the
indices and lookups must agree. The hash of `Key` makes keys collide, makes probe sequences wrap
around the end of the table and sets the high bits of the hash; small chunks make the elements span
many chunks, and the inserts cross several resizes.
-/

open LeanExport

structure Key where
  n : Nat
  deriving BEq, Inhabited

instance : Hashable Key where
  hash k :=
    if k.n % 3 == 0 then 0xFFFF
    else if k.n % 3 == 1 then (k.n % 5).toUInt64
    else 0xFFFFFFFF00000000 + (k.n % 7).toUInt64

def agrees {α} [BEq α] [Hashable α] [Inhabited α] (xs : List α) (chunkBits : Nat) : Bool := Id.run do
  let mut s : IndexSet α := .empty chunkBits
  let mut m : Std.HashMap α Nat := {}
  for x in xs do
    if s.find? x != m[x]? then
      return false
    if m[x]?.isNone then
      m := m.insert x m.size
      s := s.push x
  return s.size == m.size && (List.range s.size).all fun i => m[s.get! i]? == some i

/-- info: true -/
#guard_msgs in
#eval agrees ((List.range 3000).map fun i => Key.mk (i * 7919 % 1000)) 2

/-- info: true -/
#guard_msgs in
#eval agrees ((List.range 50000).map fun i => i * 7919 % 20011) 3

/-- info: true -/
#guard_msgs in
#eval agrees ((List.range 20000).map fun i => Lean.Name.mkNum `x (i * 7919 % 5003)) 20

/-- Pushing an element that is already present appends it again; `find?` keeps the first index. -/
def duplicatePush : Bool := Id.run do
  let mut s : IndexSet Nat := .empty 1
  s := s.push 7
  s := s.push 8
  s := s.push 7
  for i in [100:140] do
    s := s.push i
  return s.size == 43 && s.find? 7 == some 0 && s.find? 8 == some 1 && s.get! 2 == 7 &&
    s.find? 139 == some 42

/-- info: true -/
#guard_msgs in
#eval duplicatePush
