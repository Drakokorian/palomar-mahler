module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

noncomputable section
open Matrix Polynomial Finset
namespace Han

/-- Integral polynomials of constant term one in the indicated congruence class modulo nine. -/
def Allowed (ρ : ℤ[X]) : Prop :=
  ρ.coeff 0 = 1 ∧ ∃ q : ℤ[X], ρ = 1 + 6*X + 6*X^3 + 3*X^4 + 9*q

/-- Product of the first k factors obtained by substituting powers of two in the exponent. -/
def prodTo (ρ : ℤ[X]) (k : ℕ) : ℤ[X] :=
  ∏ i ∈ range k, ρ.comp (X^(2^i))

/-- Coefficient of degree j at the stabilization index j + 1. -/
def g (ρ : ℤ[X]) (j : ℕ) : ℤ := (prodTo ρ (j+1)).coeff j

/-- Hankel determinant of order n with both indices starting at zero. -/
def hankel (ρ : ℤ[X]) (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => g ρ (i.val+j.val)).det

/-- Exact p-adic divisibility order e. This formulation excludes zero for prime p. -/
def ExactOrder (p : ℤ) (e : ℕ) (z : ℤ) : Prop :=
  p^e ∣ z ∧ ¬ p^(e+1) ∣ z

/-- Han, Conjecture 2.3, for arbitrary integral higher perturbations. -/
theorem conjecture23 (ρ : ℤ[X]) (hρ : Allowed ρ) (n : ℕ) (hn : 1 ≤ n) :
    ExactOrder 3 (n-1) (hankel ρ n) := by sorry
end Han

namespace Dyadic

/-- A power of two, including one. -/
def Pow (x : ℕ) := ∃ k : ℕ, x = 2^k

/-- The square matrix of order n obtained from a doubly indexed integer family. -/
def mat (n : ℕ) (T : ℕ → ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => T i.val j.val

/-- Constant term one with the prescribed odd factors and congruence modulo two to the power t + u + 1. -/
def Allowed (ρ : ℤ[X]) (m t u : ℕ) : Prop :=
  ρ.coeff 0 = 1 ∧ ∃ (a c : ℤ) (q : ℤ[X]), Odd a ∧ Odd c ∧
    ρ = 1 + C (2^(t+u)*a)*X + C (2^t*c)*X^m + C (2^(t+u+1))*q

/-- Distance from n to the nearest multiple of m. -/
def dist (m n : ℕ) := min (n%m) (m-n%m)

/-- Hankel determinant shifted forward by one coefficient. -/
def shifted (ρ : ℤ[X]) (n : ℕ) : ℤ :=
  (mat n fun i j => Han.g ρ (i+j+1)).det

/-- Han’s Conjecture 2.1 for powers of two at least four. -/
theorem conjecture21 (ρ : ℤ[X]) (m t u : ℕ) (pm : Pow m) (hm4 : 4 ≤ m)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (h : Allowed ρ m t u) (n : ℕ) (hn : 1 ≤ n) :
    Han.ExactOrder 2 (t*(n-1)+u*min (dist m n) (dist m (n-1))) (Han.hankel ρ n) := by sorry

/-- Han’s Conjecture 2.5 for the shifted determinant. -/
theorem conjecture25 (ρ : ℤ[X]) (m t u : ℕ) (pm : m = 3 ∨ Pow m)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (h : Allowed ρ m t u) (n : ℕ) (_hn : 1 ≤ n) :
    Han.ExactOrder 2 (t*n + u*dist m n) (shifted ρ n) := by sorry
end Dyadic
