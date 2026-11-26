import LeanExport.Parse

/-!
Tests that the `LeanExport` NDJSON reader accepts the indices of names, levels and expressions in
any order, with gaps and beyond 2^64, not only the dense in-order numbering `LeanExport` writes,
and that the errors for indices bound twice or used unbound do not depend on where the index falls
relative to the dense prefix the reader stores in an array.
-/

def parse (lines : List String) : IO Unit := do
  let input := String.intercalate "\n" ("{}" :: lines) ++ "\n"
  let buf ← IO.mkRef { data := input.toUTF8 : IO.FS.Stream.Buffer }
  let env ← LeanExport.parseStream (.ofBuffer buf)
  for n in env.constOrder do
    IO.println s!"{n} : {env.constMap[n]!.type}"

def ax (name type : Nat) : String :=
  s!"\{\"axiom\":\{\"name\":{name},\"levelParams\":[],\"type\":{type},\"isUnsafe\":false}}"

-- In order (what `LeanExport` writes)

/-- info: a : Type -/
#guard_msgs in
#eval parse [
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
  "{\"il\":1,\"succ\":0}",
  "{\"ie\":0,\"sort\":1}",
  ax 1 0]

-- Out of order and with gaps: names, levels and expressions

/--
info: b.a : Type.{1}
c : Type.{1} -> Type.{1}
-/
#guard_msgs in
#eval parse [
  "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"b\"}}",
  "{\"in\":3,\"str\":{\"pre\":7,\"str\":\"a\"}}",
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"c\"}}",
  "{\"il\":5,\"succ\":0}",
  "{\"il\":2,\"succ\":5}",
  "{\"ie\":9,\"sort\":2}",
  "{\"ie\":4,\"forallE\":{\"name\":0,\"type\":9,\"body\":9,\"binderInfo\":\"default\"}}",
  ax 3 9,
  ax 1 4]

-- The dense prefix catches up with an index bound ahead of it, and reading continues past it

/--
info: a : Type
b : Type -> Type
-/
#guard_msgs in
#eval parse [
  "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"b\"}}",
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
  "{\"il\":1,\"succ\":0}",
  "{\"ie\":1,\"sort\":1}",
  "{\"ie\":0,\"sort\":1}",
  "{\"ie\":2,\"forallE\":{\"name\":0,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}",
  ax 1 0,
  ax 2 2]

-- Indices far beyond any dense prefix, next to the small indices they agree with modulo 2^64

/--
info: a : Type
b : Prop
-/
#guard_msgs in
#eval parse [
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
  "{\"in\":18446744073709551617,\"str\":{\"pre\":0,\"str\":\"b\"}}",
  "{\"il\":1,\"succ\":0}",
  "{\"ie\":0,\"sort\":1}",
  "{\"ie\":18446744073709551616,\"sort\":0}",
  ax 1 0,
  "{\"axiom\":{\"name\":18446744073709551617,\"levelParams\":[],\"type\":18446744073709551616,\"isUnsafe\":false}}"]

-- Bound twice: ahead of the dense prefix, and at the index the dense prefix has caught up to

/-- error: Expr index 5 bound twice -/
#guard_msgs in
#eval parse [
  "{\"ie\":5,\"sort\":0}",
  "{\"ie\":5,\"sort\":0}"]

/-- error: Expr index 2 bound twice -/
#guard_msgs in
#eval parse [
  "{\"ie\":2,\"sort\":0}",
  "{\"ie\":0,\"sort\":0}",
  "{\"ie\":1,\"sort\":0}",
  "{\"ie\":2,\"sort\":0}"]

/-- error: Name index 3 bound twice -/
#guard_msgs in
#eval parse [
  "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"a\"}}",
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"b\"}}",
  "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"c\"}}",
  "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"d\"}}"]

/-- error: Level index 2 bound twice -/
#guard_msgs in
#eval parse [
  "{\"il\":2,\"succ\":0}",
  "{\"il\":1,\"succ\":0}",
  "{\"il\":2,\"succ\":1}"]

-- Used before it is bound, inside and beyond the dense prefix

/-- error: Expr not found 1 -/
#guard_msgs in
#eval parse [
  "{\"ie\":0,\"sort\":0}",
  "{\"ie\":2,\"forallE\":{\"name\":0,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}"]

/-- error: Expr not found 7 -/
#guard_msgs in
#eval parse [
  "{\"ie\":3,\"sort\":0}",
  "{\"ie\":0,\"forallE\":{\"name\":0,\"type\":3,\"body\":7,\"binderInfo\":\"default\"}}"]

/-- error: Name not found 2 -/
#guard_msgs in
#eval parse ["{\"in\":1,\"str\":{\"pre\":2,\"str\":\"a\"}}"]

/-- error: Level not found 3 -/
#guard_msgs in
#eval parse ["{\"il\":1,\"succ\":3}"]
