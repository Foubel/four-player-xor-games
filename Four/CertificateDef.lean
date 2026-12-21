import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The 16 cyclic coordinates of the explicit d = 2 example. The entries of form
matrices are measured in units of 1/1024, with zero-based row and column indices. -/

namespace Four.Certificate
open Matrix

abbrev I := Fin 16
abbrev R := ZMod 1024
abbrev Mat := Matrix I I R

/-- Coordinate u = 4i + 2p + h lies at level i, component p, coefficient of ζ^h. -/
def level (u : I) := u.val / 4
def part (u : I) := u.val / 2 % 2
def digit (u : I) := u.val % 2
def ord (u : I) := 2 ^ (4 + 2 * level u)
def weight (u : I) := 2 ^ (6 - 2 * level u)
def scale (a b : I) := max (weight a) (weight b)

def unitEntry (p q : ℕ) : R := if p = q then 1 else 0
def zeta (h k : ℕ) : R := if k = 1 then -1 else if h = 1 then 1 else 0

/-- With special = true the upper blocks 12, 13, 23 are E₁₁, E₁₂, E₂₁
respectively (matrix units here numbered from one). All other upper blocks are I. -/
def upper (special : Bool) (i j p q : ℕ) : R :=
  if special && i == 1 && j == 2 then if p = 0 ∧ q = 0 then 1 else 0
  else if special && i == 1 && j == 3 then if p = 0 ∧ q = 1 then 1 else 0
  else if special && i == 2 && j == 3 then if p = 1 ∧ q = 0 then 1 else 0
  else unitEntry p q

/-- The lower block is the symplectic adjoint, sending [a b; c d] to [d −b; −c a]. -/
def block (special : Bool) (i j p q : ℕ) : R :=
  if i < j then upper special i j p q
  else if p = q then upper special j i (1 - p) (1 - q)
  else -upper special j i p q

def T (special : Bool) : Mat := Matrix.of fun u v =>
  if level u = level v then
    if part u = part v then zeta (digit u) (digit v) else 0
  else if digit u = digit v then
    (2 : R) ^ (3 + level u - level v) * block special (level u) (level v) (part u) (part v)
  else 0

/-- The scaled direct sum of J ⊗ diag(1,−1). -/
def Ω : Mat := Matrix.of fun u v =>
  if level u = level v ∧ digit u = digit v ∧ part u ≠ part v then
    if part u = digit u then (weight u : R) else -(weight u : R)
  else 0

def C₀ : Mat := Matrix.of fun u v => if u < v then Ω u v else 0
def keep (u : I) : R := if part u = 0 then 1 else 0
def D₀ : Mat := diagonal keep

def F (t C : Mat) : Mat := C * t - tᵀ * C

/-- The three groups have row numbers 7/22/23, 15/30/31, 111/126/127.
The number of entry (u,v) is 16u+v. -/
def dual (X : Mat) : R :=
  2 * (X 0 7 + X 1 6 + X 1 7) +
  8 * (X 0 15 + X 1 14 + X 1 15) +
  16 * (X 6 15 + X 7 14 + X 7 15)

/-- The single-entry formula for F evaluated on a matrix unit. -/
def entry (t : Mat) (a b : I) : Mat := Matrix.of fun u v =>
  (if u = a then t b v else 0) - (if v = b then t a u else 0)

def coefficient (a b : I) : R := dual (entry (T true) a b)

end Four.Certificate
