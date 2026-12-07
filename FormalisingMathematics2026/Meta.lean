import Lean
import Batteries

/-!
Auxiliary meta-programs for a Lean lecture
-/

open Lean Meta Elab Tactic Command

/-
# Fully reducing an expression
-/
def fullReduce (e : Expr) : MetaM Expr := do
  transform e (pre := fun e ↦ return .continue (← whnf e))

elab "#full_reduce" t:term : command =>
  withoutModifyingEnv <| runTermElabM fun _ => Term.withDeclName `_reduce do
    let e ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Term.levelMVarToParam (← instantiateMVars e)
    withTheReader Core.Context (fun ctx => ctx.setOptions (ctx.options.set `smartUnfolding false)) do
      let e ← withTransparency (mode := TransparencyMode.all) <| fullReduce e
      logInfo e

/-
# Listing all tactics
-/

def Std.Format.replaceString (fmt : Std.Format) (str : String) : Std.Format := match fmt with
  | .text _ => .text str
  | .nest indent f => .nest indent (f.replaceString str)
  | .append a b => .append (a.replaceString str) b
  | .group g behavior => .group (g.replaceString str) behavior
  | .tag n f => .tag n (f.replaceString str)
  | _ => fmt

def nameMsg (s : String) (n : Lean.Name) : Lean.MessageData :=
  let e := mkConst n
  .ofLazy
    (fun ctx? => do
      let infos : FormatWithInfos ← match ctx? with
        | .none => pure ↑(format (toString s))
        | .some ctx => ppConstNameWithInfos ctx n
      let msg := MessageData.ofFormatWithInfos ⟨infos.fmt.replaceString s, infos.infos⟩
      return Dynamic.mk msg)
    (fun mctx => instantiateMVarsCore mctx e |>.1.hasSyntheticSorry)

partial def getHeadTk (e : Expr) : Option String :=
  match e.getAppFnArgs with
  | (``ParserDescr.node, #[_, _, p])
  | (``ParserDescr.trailingNode, #[_, _, _, p])
  | (``ParserDescr.unary, #[.app _ (.lit (.strVal "withPosition")), p])
  | (``ParserDescr.unary, #[.app _ (.lit (.strVal "atomic")), p])
  | (``ParserDescr.unary, #[.app _ (.lit (.strVal "ppRealGroup")), p])
  | (``ParserDescr.unary, #[.app _ (.lit (.strVal "ppRealFill")), p])
  | (``Parser.ppRealFill, #[p])
  | (``Parser.withAntiquot, #[_, p])
  | (``Parser.leadingNode, #[_, _, p])
  | (``Parser.trailingNode, #[_, _, _, p])
  | (``Parser.group, #[p])
  | (``Parser.withCache, #[_, p])
  | (``Parser.withResetCache, #[p])
  | (``Parser.withPosition, #[p])
  | (``Parser.withOpen, #[p])
  | (``Parser.withPositionAfterLinebreak, #[p])
  | (``Parser.suppressInsideQuot, #[p])
  | (``Parser.ppRealGroup, #[p])
  | (``Parser.ppIndent, #[p])
  | (``Parser.ppDedent, #[p])
    => getHeadTk p
  | (``ParserDescr.binary, #[.app _ (.lit (.strVal "andthen")), p, q])
  | (``HAndThen.hAndThen, #[_, _, _, _, p, .lam _ _ q _])
    => getHeadTk p <|> getHeadTk q
  | (``ParserDescr.nonReservedSymbol, #[.lit (.strVal tk), _])
  | (``ParserDescr.symbol, #[.lit (.strVal tk)])
  | (``Parser.nonReservedSymbol, #[.lit (.strVal tk), _])
  | (``Parser.symbol, #[.lit (.strVal tk)])
  | (``Parser.unicodeSymbol, #[.lit (.strVal tk), _])
    => pure tk
  | _ => none

def listStx (stx : Name) :
    CommandElabM Unit := do
  let mut decls : Std.TreeMap _ _ compare := {}
  let cat := (Parser.parserExtension.getState (← getEnv)).categories.find! stx
  let env ← getEnv
  for (k, _) in cat.kinds do
    if let some tk := do getHeadTk (← (← env.find? k).value?) then
      let tk := tk.trimAscii
      decls := decls.insert tk ((decls.getD tk #[]).push k)
  let mut msg := MessageData.nil
  for (name, ks) in decls do
    for k in ks do
      msg := msg ++ nameMsg name.toString k ++ "\n"
  logInfo msg

elab "#list_stx" stx:ident : command => listStx stx.getId
