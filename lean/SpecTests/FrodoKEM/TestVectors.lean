import Spec.FrodoKEM.Spec
import SpecTests.TestUtils

/-! # FrodoKEM KAT Tests
External KAT validation against microsoft/PQCrypto-LWEKE (commit 7a4e7219).
Run with: `lake exe FrodoKEMTests` -/

namespace Spec.FrodoKEM.Test
open Spec.FrodoKEM
open Spec.Utils

def loadKatFile (path : System.FilePath) : IO (List (String × String)) := do
  let contents ← IO.FS.readFile path
  let mut pairs : List (String × String) := []
  for line in contents.splitOn "\n" do
    let line := line.trimAsciiEnd.copy
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn " = " with
    | [key, val] => pairs := pairs ++ [(key, val)]
    | _ => continue
  return pairs

def getHexField (m : List (String × String)) (key : String) (n : Nat) :
    IO (Bytes n) := do
  match m.lookup key with
  | none => throw (IO.userError s!"KAT: field not found: {key}")
  | some hex =>
    match Hex.toVector? hex n with
    | none => throw (IO.userError s!"KAT: bad hex for {key}")
    | some v => return v

def firstMismatch {n : Nat} (a b : Bytes n) : Option Nat := Id.run do
  for _h : i in [0 : n] do
    if a[i]! != b[i]! then return some i
  return none

def runKAT (label : String) (p : Params) (katPath : System.FilePath) : IO Unit := do
  let m ← loadKatFile katPath
  let s      ← getHexField m "s"      (ssLen p)
  let seedSE ← getHexField m "seedSE" (lenSE p / 8)
  let z      ← getHexField m "z"      (lenA / 8)
  let u      ← getHexField m "u"      (ssLen p)
  let salt   ← getHexField m "salt"   (lensalt p / 8)
  let exp_pk ← getHexField m "pk" (pkLen p)
  let exp_sk ← getHexField m "sk" (skLen p)
  let exp_ct ← getHexField m "ct" (ctLen p)
  let exp_ss ← getHexField m "ss" (ssLen p)

  IO.println s!"  {label} KAT"
  let t0 ← IO.monoMsNow
  let (pk, sk) := KeyGen p s seedSE z
  if pk != exp_pk then
    match firstMismatch pk exp_pk with
    | some i => IO.println s!"    pk MISMATCH at byte {i}: got {pk[i]!} exp {exp_pk[i]!}"
    | none => pure ()
    throw (IO.userError s!"{label}: pk mismatch")
  if sk != exp_sk then
    match firstMismatch sk exp_sk with
    | some i => IO.println s!"    sk MISMATCH at byte {i}"
    | none => pure ()
    throw (IO.userError s!"{label}: sk mismatch")
  let t1 ← IO.monoMsNow
  IO.println s!"    KeyGen:      {t1 - t0} ms  pk: OK  sk: OK"

  let t2 ← IO.monoMsNow
  let (ct, ss_enc) := Encapsulate p pk u salt
  if ct != exp_ct then
    match firstMismatch ct exp_ct with
    | some i => IO.println s!"    ct MISMATCH at byte {i}"
    | none => pure ()
    throw (IO.userError s!"{label}: ct mismatch")
  if ss_enc != exp_ss then
    throw (IO.userError s!"{label}: ss (enc) mismatch")
  let t3 ← IO.monoMsNow
  IO.println s!"    Encapsulate: {t3 - t2} ms  ct: OK  ss: OK"

  let t4 ← IO.monoMsNow
  let ss_dec := Decapsulate p ct sk
  if ss_dec != exp_ss then
    throw (IO.userError s!"{label}: ss (dec) mismatch")
  let t5 ← IO.monoMsNow
  IO.println s!"    Decapsulate: {t5 - t4} ms  ss: OK"
  IO.println s!"    Total:       {t5 - t0} ms  ALL OK"

end Spec.FrodoKEM.Test

def main : IO Unit := do
  IO.println "=== FrodoKEM KAT tests ==="
  let dir : System.FilePath := "Spec" / "FrodoKEM"
  let run := Spec.FrodoKEM.Test.runKAT
  -- AES variants first (faster matrix-A generation)
  run "FrodoKEM-640-AES"  Spec.FrodoKEM.FrodoKEM640_AES  (dir / "kat_640_aes.txt")
  run "FrodoKEM-976-AES"  Spec.FrodoKEM.FrodoKEM976_AES  (dir / "kat_976_aes.txt")
  run "FrodoKEM-1344-AES" Spec.FrodoKEM.FrodoKEM1344_AES (dir / "kat_1344_aes.txt")
  -- SHAKE variants (slower: pure-Lean Keccak for matrix-A generation)
  run "FrodoKEM-640-SHAKE"  Spec.FrodoKEM.FrodoKEM640_SHAKE  (dir / "kat_640_shake.txt")
  run "FrodoKEM-976-SHAKE"  Spec.FrodoKEM.FrodoKEM976_SHAKE  (dir / "kat_976_shake.txt")
  run "FrodoKEM-1344-SHAKE" Spec.FrodoKEM.FrodoKEM1344_SHAKE (dir / "kat_1344_shake.txt")
  IO.println "=== All FrodoKEM KAT tests passed ==="
