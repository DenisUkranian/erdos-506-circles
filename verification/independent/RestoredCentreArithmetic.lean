import Lean.Elab.Tactic.Omega

/-!
# Independent arithmetic checks for the restored-centre arguments

These proofs use only the pinned Lean distribution. They do not import Mathlib
or Wrona's development. They certify the integer consequences below, not the
geometric reductions or the external Melchior, Langer, and Cuntz theorems.
Every mathematical input to the arithmetic is explicit in the hypotheses.
-/

namespace IndependentCircleArithmetic

theorem thirteen_profiles (b3 b4 b5 b6 : Int)
    (_h3 : 0 ≤ b3) (_h4 : 0 ≤ b4) (_h5 : 0 ≤ b5)
    (h6 : 0 ≤ b6) (h6cap : b6 ≤ 4)
    (htriples : b3 + 4*b4 + 10*b5 + 20*b6 = 286)
    (hmelchior : 0 ≤ 3*b3 - 5*b5 - 12*b6 - 39)
    (hcombined : 39 ≤ (3*b3 - 5*b5 - 12*b6 - 39) +
      (6*b3 + 12*b4 + 20*b5 + 30*b6 - 780))
    (hrestored : 0 ≤ 156 + (3*b3 - 5*b5 - 12*b6 - 39) -
      9*(b3 + b4 + b5 + b6 - 60)) :
    (b3 = 36 ∧ b4 = 35 ∧ b5 = 3 ∧ b6 = 4) ∨
    (b3 = 38 ∧ b4 = 32 ∧ b5 = 4 ∧ b6 = 4) := by
  let B := b3 + b4 + b5 + b6
  have hB_lower : 1547 ≤ 20*B + 2*b6 := by dsimp [B]; omega
  have hB_upper : 7*B ≤ 541 + 2*b6 := by dsimp [B]; omega
  have hB : B = 77 ∨ B = 78 := by omega
  have hB78 : B = 78 := by dsimp [B] at *; omega
  have hb6 : b6 = 4 := by dsimp [B] at *; omega
  omega

theorem four_six_block_degrees (a0 a1 a2 a3 a4 : Int)
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (hpoints : a0 + a1 + a2 + a3 + a4 = 13)
    (hincidences : a1 + 2*a2 + 3*a3 + 4*a4 = 24)
    (hpairs : a2 + 3*a3 + 6*a4 ≤ 12) :
    10 ≤ a2 + a3 + a4 := by
  omega

theorem thirteen_contradiction (b3 b4 b5 b6 : Int)
    (h3 : 0 ≤ b3) (h4 : 0 ≤ b4) (h5 : 0 ≤ b5)
    (h6 : 0 ≤ b6) (h6cap : b6 ≤ 4)
    (htriples : b3 + 4*b4 + 10*b5 + 20*b6 = 286)
    (hmelchior : 0 ≤ 3*b3 - 5*b5 - 12*b6 - 39)
    (hcombined : 39 ≤ (3*b3 - 5*b5 - 12*b6 - 39) +
      (6*b3 + 12*b4 + 20*b5 + 30*b6 - 780))
    (hrestored : 0 ≤ 156 + (3*b3 - 5*b5 - 12*b6 - 39) -
      9*(b3 + b4 + b5 + b6 - 60))
    (hdegree_slack : b6 = 4 → 10 ≤ 3*b3 - 5*b5 - 12*b6 - 39) : False := by
  have hp := thirteen_profiles b3 b4 b5 b6 h3 h4 h5 h6 h6cap htriples
    hmelchior hcombined hrestored
  have hh : b6 = 4 := by omega
  have hk := hdegree_slack hh
  omega

theorem fourteen_contradiction (b3 b4 b5 b6 b7 : Int)
    (h3 : 0 ≤ b3) (h4 : 0 ≤ b4) (h5 : 0 ≤ b5)
    (h6 : 0 ≤ b6) (h7 : 0 ≤ b7)
    (htriples : b3 + 4*b4 + 10*b5 + 20*b6 + 35*b7 = 364)
    (hmelchior : 0 ≤ 3*b3 - 5*b5 - 12*b6 - 21*b7 - 42)
    (hlanger : 0 ≤ 6*b3 + 12*b4 + 20*b5 + 30*b6 + 42*b7 - 980)
    (hrestored : 0 ≤ 182 + (3*b3 - 5*b5 - 12*b6 - 21*b7 - 42) -
      9*(b3 + b4 + b5 + b6 + b7 - 72)) : False := by
  omega

theorem fifteen_contradiction (b3 b4 b5 b6 b7 : Int)
    (h3 : 0 ≤ b3) (h4 : 0 ≤ b4) (h5 : 0 ≤ b5)
    (h6 : 0 ≤ b6) (_h7 : 0 ≤ b7)
    (htriples : b3 + 4*b4 + 10*b5 + 20*b6 + 35*b7 = 455)
    (hmelchior : 0 ≤ 3*b3 - 5*b5 - 12*b6 - 21*b7 - 45)
    (hlanger : 0 ≤ 6*b3 + 12*b4 + 20*b5 + 30*b6 + 42*b7 - 1200)
    (hrestored : 0 ≤ 210 + (3*b3 - 5*b5 - 12*b6 - 21*b7 - 45) -
      9*(b3 + b4 + b5 + b6 + b7 - 84)) : False := by
  omega

theorem eleven_four_five_blocks (a0 a1 a2 a3 a4 a5 : Int)
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (_h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5)
    (hpoints : a0+a1+a2+a3+a4+a5 = 11)
    (hincidences : a1+2*a2+3*a3+4*a4+5*a5 = 20)
    (hpairs : a2+3*a3+6*a4+10*a5 ≤ 12) :
    9 ≤ a0+2*a2+a3+2*a5 := by
  omega

theorem eleven_five_five_blocks (a0 a1 a2 a3 a4 a5 : Int)
    (h0 : 0 ≤ a0) (_h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (_h3 : 0 ≤ a3) (_h4 : 0 ≤ a4) (h5 : 0 ≤ a5)
    (hpoints : a0+a1+a2+a3+a4+a5 = 11)
    (hincidences : a1+2*a2+3*a3+4*a4+5*a5 = 25)
    (hpairs : a2+3*a3+6*a4+10*a5 ≤ 20) :
    10 ≤ a0+2*a2+a3+2*a5 := by
  omega

theorem eleven_six_five_blocks (a0 a1 a2 a3 a4 a5 : Int)
    (h0 : 0 ≤ a0) (_h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (_h3 : 0 ≤ a3) (_h4 : 0 ≤ a4) (h5 : 0 ≤ a5)
    (hpoints : a0+a1+a2+a3+a4+a5 = 11)
    (hincidences : a1+2*a2+3*a3+4*a4+5*a5 = 30)
    (hpairs : a2+3*a3+6*a4+10*a5 ≤ 30) :
    8 ≤ a0+2*a2+a3+2*a5 := by
  omega

theorem eleven_six_equality (a0 a1 a2 a3 a4 a5 : Int)
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5)
    (hpoints : a0+a1+a2+a3+a4+a5 = 11)
    (hincidences : a1+2*a2+3*a3+4*a4+5*a5 = 30)
    (hpairs : a2+3*a3+6*a4+10*a5 ≤ 30)
    (hresidues : a0+2*a2+a3+2*a5 ≤ 8) :
    a0 = 0 ∧ a1 = 2 ∧ a2 = 0 ∧ a3 = 8 ∧ a4 = 1 ∧ a5 = 0 := by
  omega

end IndependentCircleArithmetic

#print axioms IndependentCircleArithmetic.thirteen_profiles
#print axioms IndependentCircleArithmetic.four_six_block_degrees
#print axioms IndependentCircleArithmetic.thirteen_contradiction
#print axioms IndependentCircleArithmetic.fourteen_contradiction
#print axioms IndependentCircleArithmetic.fifteen_contradiction
#print axioms IndependentCircleArithmetic.eleven_four_five_blocks
#print axioms IndependentCircleArithmetic.eleven_five_five_blocks
#print axioms IndependentCircleArithmetic.eleven_six_five_blocks
#print axioms IndependentCircleArithmetic.eleven_six_equality
