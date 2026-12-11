module

public import Std

@[expose] public section

/-! Integer certificates for both parameter tables and degree-16 batching. -/

namespace EllipticCodes.FiniteBounds

def sumBelow (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun a i => a + f i) 0

/-- Dimension of L((mA-1-ku-j)O) on an elliptic curve, accounting for
dim L(0) = 1 and the Weierstrass gap at pole order 1. -/
def poleDimension (mA cost : Nat) : Nat :=
  if cost < mA then max 1 (mA - 1 - cost) else 0

def coefficients (k A m b J : Nat) : Nat :=
  sumBelow (J+1) fun u =>
    sumBelow (min b u + 1) fun j => poleDimension (m*A) (k*u+j)

def localRank (k A m b J : Nat) : Nat :=
  sumBelow (J+1) fun u =>
    if k*u < m*A then
      sumBelow m fun r => min (m-r) ((min u r + 1) - (u-b))
    else 0

def monomials (jets degree : Nat) : Nat :=
  if jets = 1 then degree + 1 else (degree+2)*(degree+1)/2

/-- Difference of the two bidegree dimensions in Proposition 6.2. -/
def quotientBound (jets Z M H J : Nat) : Nat :=
  (Z+1)*monomials jets M -
    (if H ≤ Z ∧ J ≤ M then (Z-H+1)*monomials jets (M-J) else 0)

def exceptional (n k b J H power : Nat) : Nat :=
  let M := n*(1+2*k*(J-1))
  let Z := n*(power+2*k*H)
  power*(b+1)*(quotientBound 2 Z M H J + (J+1)*quotientBound 1 Z M H J)

def smallRow (n k A m b J N nR : Nat) : Prop :=
  coefficients k A m b J = N ∧ n * localRank k A m b J = nR ∧
    nR < N ∧ A*A < n*k

instance (n k A m b J N nR : Nat) : Decidable (smallRow n k A m b J N nR) := by
  unfold smallRow
  infer_instance

/-- Exact natural-number inequalities certifying each row of Table 2. -/
def largeRow (k A b J surplus H bits powerBits : Nat) : Prop :=
  let n := 2^18
  let N := coefficients k A 40 b J
  let nR := n * localRank k A 40 b J
  let M := n*(1+2*k*(J-1))
  let H₁₆ := (16*J*nR)/(N-nR)
  0 < surplus ∧ N = nR + surplus ∧ H = (J*nR)/(N-nR) ∧
    A*A < n*(k-1) ∧ k*(A*A) + n*n < k*n*(k-1) ∧
    (b+1)*J*(M+J+2) < 2^52 ∧
    exceptional n k b J H 1 < 2^bits ∧ bits ≤ 103 ∧
    exceptional n k b J H₁₆ 16 < 2^powerBits ∧ powerBits ≤ 111

instance (k A b J surplus H bits powerBits : Nat) :
    Decidable (largeRow k A b J surplus H bits powerBits) := by
  unfold largeRow
  infer_instance

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

theorem small_table :
    smallRow 49 3 12 7 3 28 4122 4116 ∧
    smallRow 60 9 23 8 3 20 6639 6600 ∧
    smallRow 65 5 18 6 3 19 4032 4030 := by decide +kernel

theorem half_rate : largeRow 131072 182427 10 56 6178304 17119 102 110 := by decide +kernel
theorem quarter_rate : largeRow 65536 124466 16 76 4251700 46840 103 111 := by decide +kernel
theorem eighth_rate : largeRow 32768 85224 20 105 22793225 14116 101 109 := by decide +kernel
theorem sixteenth_rate : largeRow 16384 58354 24 143 18481845 27118 101 109 := by decide +kernel

end EllipticCodes.FiniteBounds
