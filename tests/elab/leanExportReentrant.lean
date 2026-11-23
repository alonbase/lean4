import LeanExport.Basic
import LeanExport.Parse

/-!
Exporting a string literal first exports `Char.ofNat` and `String.ofList`. If one of them contains
the same literal, the literal is exported again while its first export is still in progress. That
cannot happen with `Init`, but it can with a custom prelude. Tests that the export stays readable.
-/

open Lean

def reentrantEnv : IO Environment := do
  let str : Expr := .const `String []
  let lit : Expr := .lit (.strVal "x")
  let decls : List Declaration := [
    .axiomDecl { name := `String, levelParams := [], type := .sort 1, isUnsafe := false },
    .axiomDecl { name := `f, levelParams := [], type := .forallE `a str str .default,
                 isUnsafe := false },
    .defnDecl { name := ``Char.ofNat, levelParams := [], type := str, value := lit,
                hints := .opaque, safety := .safe },
    .defnDecl { name := `root, levelParams := [], type := str, value := .app (.const `f []) lit,
                hints := .opaque, safety := .safe }]
  decls.foldlM (init := ← mkEmptyEnvironment) fun env d =>
    match env.addDeclCore 0 0 d none (doCheck := false) with
    | .ok env => pure env
    | .error _ => throw <| .userError s!"cannot add {d.getNames}"

/-- info: ok: #[String, f, Char.ofNat, root] -/
#guard_msgs in
#eval show IO Unit from do
  let env ← reentrantEnv
  let (out, ()) ← IO.FS.withIsolatedStreams (isolateStderr := false) do
    LeanExport.M.run env do
      LeanExport.initState env
      LeanExport.dumpConstant `root
  let buf ← IO.mkRef { data := ("{}\n" ++ out).toUTF8 : IO.FS.Stream.Buffer }
  let exported ← LeanExport.parseStream (.ofBuffer buf)
  IO.println s!"ok: {exported.constOrder}"
