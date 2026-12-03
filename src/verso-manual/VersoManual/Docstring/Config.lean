/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Options

public section
open Lean MonadOptions

register_option verso.docstring.elabMarkdown : Bool := {
  defValue := true
  descr := "Whether to heuristically elaborate Lean code in Markdown docstrings in Verso"
}

register_option verso.docstring.allowDeprecated : Bool := {
  defValue := false
  descr := "Whether to accept documentation for deprecated names"
}

register_option verso.docstring.allowMissing : Bool := {
  defValue := false
  descr := "Whether to accept missing documentation. If false, missing docstrings are errors rather than warnings."
}

register_option verso.docstring.showPropDefs : Bool := {
  defValue := false
  descr := "Whether to display the defining body of `Prop`-valued definitions (`def` and `abbrev`) alongside their signature."
}

register_option verso.docstring.showTypeDefs : Bool := {
  defValue := false
  descr := "Whether to display the defining body of `Type`-valued definitions (`def` and `abbrev` returning `Type u` or `Sort u` other than `Prop`) alongside their signature."
}

namespace Verso.Genre.Manual.Docstring

def getElabMarkdown [Monad m] [MonadOptions m] : m Bool := do
  return (← getOptions).get verso.docstring.elabMarkdown.name verso.docstring.elabMarkdown.defValue

def getAllowDeprecated [Monad m] [MonadOptions m] : m Bool := do
  return (← getOptions).get verso.docstring.allowDeprecated.name verso.docstring.allowDeprecated.defValue

def getAllowMissing [Monad m] [MonadOptions m] : m Bool := do
  return (← getOptions).get verso.docstring.allowMissing.name verso.docstring.allowMissing.defValue

def getShowPropDefs [Monad m] [MonadOptions m] : m Bool := do
  return (← getOptions).get verso.docstring.showPropDefs.name verso.docstring.showPropDefs.defValue

def getShowTypeDefs [Monad m] [MonadOptions m] : m Bool := do
  return (← getOptions).get verso.docstring.showTypeDefs.name verso.docstring.showTypeDefs.defValue
