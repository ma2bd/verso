/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
meta import all VersoManual.Docstring

namespace Verso.Tests.VersoManual.Docstring

open Verso.Genre.Manual

/-! ## Tests for `indentColumn`

`indentColumn` finds the smallest indentation of any nonblank line, which is the common indentation
to strip when rendering a docstring's code block.
-/

/-- info: 0 -/
#test_msgs in
#eval indentColumn ""
/-- info: 0 -/
#test_msgs in
#eval indentColumn "abc"
/-- info: 3 -/
#test_msgs in
#eval indentColumn "   abc"
/-- info: 3 -/
#test_msgs in
#eval indentColumn "   abc\n\n   def"
/-- info: 2 -/
#test_msgs in
#eval indentColumn "   abc\n\n  def"
/-- info: 2 -/
#test_msgs in
#eval indentColumn "   abc\n\n  def\n    a"

/-! ## Tests for `verso.docstring.showPropDefs` (`isPropDef` and `Signature.forName`) -/

section ShowPropDefs

/-- Simple predicate. -/
def symEq {α : Type} (x y : α) : Prop := x = y ∧ y = x

/-- Point-free predicate. -/
def isZeroPF : Nat → Prop := fun n => n = 0

/-- Quantified predicate. -/
def leAll (n : Nat) : Prop := ∀ m : Nat, n ≤ m

/-- Pattern-matching predicate. -/
def optPos : Option Nat → Prop
  | none => True
  | some n => n > 0

/-- Structurally recursive predicate. -/
def allPos : List Nat → Prop
  | [] => True
  | x :: xs => x > 0 ∧ allPos xs

/-- Well-founded recursive predicate. -/
def wfPred (n : Nat) : Prop :=
  if n = 0 then True else wfPred (n / 2)

/-- Abbrev predicate. -/
abbrev myAbbrev (n : Nat) : Prop := n = 0

/-- Alias of `Prop`. -/
abbrev MyProp := Prop

/-- Predicate returning a `Prop` alias. -/
def aliasPred (n : Nat) : MyProp := n > 0

/-- Set-like non-`Prop` alias. -/
def MySet (α : Type) := α → Prop

/-- Value returning a set-like alias (not syntactically `Prop`). -/
def emptyMySet : MySet Nat := fun _ => False

/-- Non-`Prop` computable def. -/
def double (n : Nat) : Nat := n + n

/-- Theorem (not a `def`). -/
theorem zeroEq : 0 = 0 := rfl

open Lean Verso.Genre.Manual.Block.Docstring in
/--
info: symEq: isPropDef=true
isZeroPF: isPropDef=true
leAll: isPropDef=true
optPos: isPropDef=true
allPos: isPropDef=true
wfPred: isPropDef=true
myAbbrev: isPropDef=true
aliasPred: isPropDef=true
emptyMySet: isPropDef=false
double: isPropDef=false
zeroEq: isPropDef=false
-/
#test_msgs in
#eval show MetaM Unit from do
  for c in [``symEq, ``isZeroPF, ``leAll, ``optPos, ``allPos, ``wfPred,
            ``myAbbrev, ``aliasPred, ``emptyMySet, ``double, ``zeroEq] do
    IO.println s!"{c.getString!}: isPropDef={← isPropDef c}"

open Lean Verso.Genre.Manual.Block.Docstring in
/--
info: Verso.Tests.VersoManual.Docstring.symEq {α : Type} (x y : α) : Prop
---
Verso.Tests.VersoManual.Docstring.symEq {α : Type} (x y : α) : Prop :=
  x = y ∧ y = x
-/
#test_msgs in
#eval show MetaM Unit from do
  let s0 ← Signature.forName ``symEq (showBody := false)
  let s1 ← Signature.forName ``symEq (showBody := true)
  IO.println s0.wide.toString
  IO.println "---"
  IO.println s1.wide.toString

open Lean Verso.Genre.Manual.Block.Docstring in
/--
info: Verso.Tests.VersoManual.Docstring.allPos : List Nat → Prop :=
  fun x =>
    match x with
    | [] => True
    | x :: xs => x > 0 ∧ allPos xs
---
Verso.Tests.VersoManual.Docstring.wfPred (n : Nat) : Prop :=
  if n = 0 then True else wfPred (n / 2)
-/
#test_msgs in
#eval show MetaM Unit from do
  let sRec ← Signature.forName ``allPos (showBody := true)
  let sWf ← Signature.forName ``wfPred (showBody := true)
  IO.println sRec.wide.toString
  IO.println "---"
  IO.println sWf.wide.toString

/-- Type alias (`abbrev` returning `Type`). -/
abbrev NatList : Type := List Nat

/-- Structure (not a `def`). -/
structure DummyStruct where
  /-- Dummy field. -/
  val : Nat

open Lean Verso.Genre.Manual.Block.Docstring in
/--
info: MySet: isTypeDef=true
NatList: isTypeDef=true
MyProp: isTypeDef=true
symEq: isTypeDef=false
emptyMySet: isTypeDef=false
double: isTypeDef=false
zeroEq: isTypeDef=false
DummyStruct: isTypeDef=false
-/
#test_msgs in
#eval show MetaM Unit from do
  for c in [``MySet, ``NatList, ``MyProp, ``symEq, ``emptyMySet, ``double, ``zeroEq, ``DummyStruct] do
    IO.println s!"{c.getString!}: isTypeDef={← isTypeDef c}"

open Lean Verso.Genre.Manual.Block.Docstring in
/--
info: Verso.Tests.VersoManual.Docstring.MySet (α : Type) : Type := α → Prop
---
Verso.Tests.VersoManual.Docstring.NatList : Type := List Nat
-/
#test_msgs in
#eval show MetaM Unit from do
  let s1 ← Signature.forName ``MySet (showBody := true)
  let s2 ← Signature.forName ``NatList (showBody := true)
  IO.println s1.wide.toString
  IO.println "---"
  IO.println s2.wide.toString

end ShowPropDefs
