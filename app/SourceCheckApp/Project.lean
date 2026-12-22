import LeanNativeShell.Manifest

/-! # SourceCheckApp.Project

Generates the XcodeGen spec for the Lean SourceCheck Mac Catalyst GUI
(`lake exe ios-project <out-dir>`). -/

open LeanNativeShell

def manifest : Manifest where
  name := "SourceCheck"
  displayName := "Lean SourceCheck"
  bundleId := "org.leanplusplus.sourcecheck"
  version := .fixed "0.1.0" "1"
  mac := .catalyst
  macSandbox := none
  uses := ["open"]

def main (args : List String) : IO UInt32 := manifest.main args
