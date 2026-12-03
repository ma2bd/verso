/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Lean.Meta
public import Lean.Meta.Basic
import Lean.PrettyPrinter.Delaborator
import Lean.Parser.Command

open Lean
open Lean.PrettyPrinter Delaborator

namespace Verso.Genre.Manual.Block.Docstring

open Parser Command Term in
meta def declSigWithId := leading_parser termParser maxPrec >> declSig

def stripNS : Syntax → Syntax
  | .ident info substr x pre => .ident info substr x.getString!.toName pre
  | .node info kind args => .node info kind (args.map stripNS)
  | other => other

def stripInfo : Syntax → Syntax
  | .ident _ substr x pre => .ident .none substr x pre
  | .node _ kind args => .node .none kind (args.map stripInfo)
  | .atom _ x => .atom .none x
  | .missing => .missing

/--
Strip an explicit `_root_` from each identifier, to work around configuration problems in the pretty
printer
-/
def stripRootPrefix (stx : Syntax) : Syntax :=
  stx.rewriteBottomUp fun
  | .ident info substr x pre => .ident info substr (x.replacePrefix `_root_ .anonymous) pre
  | s => s

/--
Whether `c` is a `Prop`-valued definition (`def` or `abbrev`, not a theorem, axiom, or inductive).
-/
public def isPropDef (c : Name) : MetaM Bool := do
  let .defnInfo di ← getConstInfo c | return false
  Meta.forallTelescope di.type fun _ body => do
    return (← Meta.whnf body).isProp

/--
Whether `c` is a `Type`-valued (non-`Prop` `Sort`) definition (`def` or `abbrev`, not a structure
or inductive).
-/
public def isTypeDef (c : Name) : MetaM Bool := do
  let .defnInfo di ← getConstInfo c | return false
  Meta.forallTelescope di.type fun _ body => do
    let b ← Meta.whnf body
    return b.isSort && !b.isProp

/--
Extract a readable value expression for a definition `c`.

For non-recursive safe definitions, this is `di.value`. For recursive safe definitions, this uses
the unfolding equation `c.eq_def` (via `Meta.getUnfoldEqnFor?`) so structural and well-founded
recursion render as their source-level body rather than kernel `brecOn` or `WellFounded.fix` terms.
Unsafe or partial definitions, and definitions whose unfolding equation cannot be extracted, return
`none`.
-/
def defValueForDisplay? (c : Name) (di : DefinitionVal) : MetaM (Option Expr) := do
  if di.safety != .safe then return none
  if !(← Meta.isRecursiveDefinition c) then
    return some di.value
  try
    let some eqDef ← Meta.getUnfoldEqnFor? c | return none
    let eqInfo ← getConstInfo eqDef
    let eqType := eqInfo.instantiateTypeLevelParams (di.levelParams.map mkLevelParam)
    Meta.forallTelescope eqType fun xs body => do
      let some (_, _, rhs) := body.eq? | return none
      Meta.mkLambdaFVars xs rhs
  catch _ =>
    return none

/--
Postprocess Lean's own `ppSignature` to remove the namespace (used for constructors) and any
`_root_` prefixes that have snuck in. The latter is not strictly correctness preserving, but it's an
expedient hack. It also removes the info from the constant's name if requested, to avoid unwanted
linking from a definition site to itself. When `showBody` is `true` and `c` is a safe definition
with a displayable body, its defining expression is appended after `:=`.
-/
public def ppSignature (c : Name) (showNamespace : Bool := true) (openDecls : List OpenDecl := [])
    (constantInfo : Bool := true) (showBody : Bool := false) : MetaM FormatWithInfos :=
  withTheReader Core.Context (fun ρ => {ρ with openDecls := ρ.openDecls ++ openDecls}) <| do
  let decl ← getConstInfo c
  let e := .const c (decl.levelParams.map mkLevelParam)
  let bodyVal? ←
    if showBody then
      match decl with
      | .defnInfo di => defValueForDisplay? c di
      | _ => pure none
    else pure none
  let postprocessSig (stx : Term) : MetaM Syntax := do
    let stx : Syntax ←
      stripRootPrefix <$>
      if showNamespace then pure stx.raw
      else
        match stx with
        | `(declSigWithId|$nameUniv $argsRet:declSig ) => do
          `(declSigWithId|$(⟨stripNS nameUniv⟩) $argsRet) <&> (·.raw)
        | _ => pure stx.raw
    if constantInfo then pure stx
    else
      match stx with
      | `(declSigWithId|$nameUniv $argsRet:declSig ) => do
        `(declSigWithId|$(⟨stripInfo nameUniv⟩) $argsRet) <&> (·.raw)
      | _ => pure stx
  match bodyVal? with
  | none =>
    let (stx, infos) ← delabCore e (delab := delabConstWithSignature)
    let stx ← postprocessSig stx
    return ⟨← ppTerm ⟨stx⟩, infos⟩  -- HACK: not a term
  | some val =>
    let baseLen := (← getLCtx).size
    let bodyBox ← IO.mkRef (⟨.missing⟩ : Term)
    let (sigStx, infos) ← delabCore e (delab := do
      let e ← SubExpr.getExpr
      let idStx ← SubExpr.descend e 0 <|
        withOptions (pp.universes.set · true |> (pp.fullNames.set · true)) delabConst
      let ty ← Meta.inferType e
      SubExpr.descend ty 1 <| delabForallParamsWithSignature fun groups type => do
        let fvars := (← getLCtx).getFVars.extract baseLen
        let body := val.beta fvars
        let bStx ← SubExpr.descend body 2 delab
        bodyBox.set bStx
        let info ← MonadRef.mkInfoFromRefPos
        let stx := Syntax.node2 info `Lean.PrettyPrinter.Delaborator.declSigWithId idStx.raw
          (Syntax.node2 info `Lean.Parser.Command.declSig
            (Syntax.node info `null (groups.map (·.raw)))
            (Syntax.node2 info `Lean.Parser.Term.typeSpec (Syntax.atom info ":") type.raw))
        return ⟨stx⟩)
    let sigFmt ← ppTerm ⟨← postprocessSig sigStx⟩
    let bodyFmt ← ppTerm ⟨stripRootPrefix (← bodyBox.get).raw⟩
    let fmt := Std.Format.group (sigFmt ++ " :=" ++ Std.Format.nest 2 (Std.Format.line ++ bodyFmt))
    return ⟨fmt, infos⟩

def nameString (x : Name) (showNamespace : Bool) :=
  if showNamespace then x.toString
  else
    match x with
    | .str _ s => s
    | _ => x.toString

public def ppName (c : Name) (showUniverses := true) (showNamespace : Bool := true) (openDecls : List OpenDecl := []) : MetaM FormatWithInfos :=
  MonadWithReaderOf.withReader (fun (ρ : Core.Context) => {ρ with openDecls := ρ.openDecls ++ openDecls}) <|do
  let decl ← getConstInfo c
  let e := .const c (decl.levelParams.map mkLevelParam)
  let (stx, infos) ← withOptions (pp.universes.set · true |> (pp.fullNames.set · true)) <|
    delabCore e (delab := delabConst)
  -- The special-casing here is to allow the `showNamespace` setting to work. This is perhaps too
  -- big of a hammer...
  match stx with
    | `($x:ident.{$uni,*}) =>
      let unis : Format ← do
        if showUniverses then
          let us ← uni.getElems.toList.mapM (ppCategory `level ·.raw)
          pure <| ".{" ++ Format.joinSep us ", " ++ "}"
        else
          pure .nil

      return ⟨Std.Format.tag SubExpr.Pos.root (.text (nameString x.getId showNamespace)) ++ unis, infos⟩
    | `($x:ident) =>
      return ⟨Std.Format.tag SubExpr.Pos.root (Std.Format.text (nameString x.getId showNamespace)), infos⟩
    | _ =>
      return ⟨← ppTerm stx, infos⟩
