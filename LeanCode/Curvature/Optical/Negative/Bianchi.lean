import Curvature.Optical.Negative.Bianchi.Identity
import Curvature.Optical.Negative.Bianchi.Bounds

/-!
# The outgoing null Bianchi identity with bounded remainder

Lemma 73.7 (`st:mainresultpres:retained-null:bianchi`). The
undifferentiated terms in the full identity give a single smooth
screen covector throughout the phase domain.
-/

open Module Set TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) (o : f.Oriented) (b : Basis ι ℝ (ℝ × E))

theorem outgoing_bianchi :
    f.screen.IsForm b (f.bianchiError o) ∧ ∀ p ∈ O,
      f.screen.derivative b f.L f.betaBar p = -f.screen.dP f.rho p +
        f.star o (f.screen.dP (f.sigmaField o)) p + f.bianchiError o p ∧
      f.screenNorm (f.bianchiError o) p ≤
        4 * (f.screenNorm f.chi p + f.spatialNorm p (Tensor.ofFormField (a.second p.1) p.2) +
          Real.sqrt (a.h p.1 p.2 (Phase.logGradient a p) (Phase.logGradient a p)) +
          f.screenNorm f.zeta p) *
        (f.screenNorm f.alpha p + f.screenNorm f.beta p + |f.rho p| + |f.sigmaField o p| +
          f.screenNorm f.betaBar p) :=
  ⟨f.isForm_bianchiError o b, fun _ hp => ⟨f.bianchi_transport o b hp,f.bianchiError_bound o hp⟩⟩

end Curvature.Optical.Negative
