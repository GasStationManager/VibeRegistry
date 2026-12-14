/-
MIT License

Copyright (c) 2026 G. D. Partin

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

Copyright (c) 2026 G. D. Partin and the Lean Pool contributors.
Adapted review contributions by Vasily Ilin, LeanPool PR #1325, under Apache-2.0.
Registry specification only. The proof is in the pinned source.
Source https://github.com/gpartin/LeanLorentzInvariance/blob/42c525ca70cd0b86e2459a1645851ba2e6a87897/LeanLorentz/FreeWaveDispersion.lean
-/

import Mathlib

namespace LeanLorentz
noncomputable section

theorem centered_bond_quartic_bounds (x : ℝ) (hx : |x| ≤ 1) :
    x^2 - x^4/12 ≤ 2*(1-Real.cos x) ∧
      2*(1-Real.cos x) ≤ x^2 - x^4/12 + x^6/360 := by sorry

end
end LeanLorentz
