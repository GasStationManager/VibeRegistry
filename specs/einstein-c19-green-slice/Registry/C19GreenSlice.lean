/-
MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from https://github.com/gpartin/LeanEinsteinDerivation/blob/e30a7ca6ec72e5f1f3bb55879993af4def112fe8/LeanEinstein/Stage2/C19GreenSlices.lean
-/
import Mathlib

namespace LeanEinstein
noncomputable section

def c19SliceDiagonal (x y : ℝ) : ℝ :=
  (2/3)*(6-Real.cos x-Real.cos y-Real.cos x*Real.cos y)

def c19SliceAdjacent (x y : ℝ) : ℝ :=
  (2/3)*(1+Real.cos x+Real.cos y)

def latticeSliceDiscriminant (a b : ℝ) : ℝ := Real.sqrt (a^2-b^2)

theorem c19_slice_discriminant_lower (x y : ℝ) (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) :
    max |x| |y| / Real.pi ≤
      latticeSliceDiscriminant (c19SliceDiagonal x y) (c19SliceAdjacent x y) := by sorry
end
end LeanEinstein
