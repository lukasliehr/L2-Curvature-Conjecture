import Curvature.Initial.ForcedStrip.Phase.Defects
import Curvature.Initial.ForcedStrip.Phase.Drift
import Curvature.Initial.ForcedStrip.Phase.Joint

/-!
# Ambient phase and closed-strip charts

Definition 49.5 (`st:initial-angular:setting`), parts (S1) and (S2).
The coordinate constraints are the frame contractions in
`S1.scalar_defect` and `S1.momentum_defect`. The unshifted
inverse is smooth jointly by `S2.smooth_joint`. The drift remains
tangent on both closed faces by `S2.drift`. The phase equation
uses the second form defined with the geometric quantities in (S3).
-/
