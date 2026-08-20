/-
# The Ring of Uniform Tightness

`O_P(1)` is a commutative ring, `o_P(1)` is an ideal inside it, and asymptotic
equality is equality in the quotient.  See the individual modules:

* `TightnessRing.OpRing`         — the ring, the ideal, the quotient, tightness
* `TightnessRing.MEstimator`     — asymptotic linearity of M-estimators
* `TightnessRing.Rates`          — finite-sample bounds as ideal membership
* `TightnessRing.Interop`        — the same structure on triangular arrays
* `TightnessRing.MEstimatorArray`— M-estimators on triangular arrays
-/
import TightnessRing.OpRing
import TightnessRing.MEstimator
import TightnessRing.Rates
import TightnessRing.Interop
import TightnessRing.MEstimatorArray
import TightnessRing.Equicontinuity
