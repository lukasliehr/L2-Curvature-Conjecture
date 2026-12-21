import Curvature.Graph.Heights.Equation

/-!
# A localized correction in a Banach target

The implicit equation of Lemma 28.24 uses a fixed bounded
extension map. At zero displacement its derivative in the
unknown is that of the initial equation, since the correction
vanishes on the whole zero-displacement slice.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.Heights
open Rectangle (pair)

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Rectangle.Domain E → F) (L : (ℝ × X) × E → W) (T : W →L[ℝ] F)

def residual (z : (ℝ × X) × E) := f (pair z.1.1 z.2) + T (L z - L ((z.1.1,0),z.2))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem residual_zero (s : ℝ) (u : E) : residual f L T ((s,0),u) = f (pair s u) := by
  simp [residual]

theorem residual_smooth {s : ℝ} {u : E}
    (hf : ContDiffAt ℝ ∞ f (pair s u))
    (hl : ContDiffAt ℝ ∞ L ((s,0),u)) :
    ContDiffAt ℝ ∞ (residual f L T) ((s,0),u) := by
  have hp : ContDiff ℝ ∞ (fun z : (ℝ × X) × E => pair z.1.1 z.2) :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ E).symm.contDiff.comp
      (contDiff_fst.fst.prodMk contDiff_snd)
  have he : ContDiff ℝ ∞ (fun z : (ℝ × X) × E => ((z.1.1,(0:X)),z.2)) :=
    (contDiff_fst.fst.prodMk contDiff_const).prodMk contDiff_snd
  exact (hf.comp ((s,0),u) hp.contDiffAt).add
    (T.contDiff.contDiffAt.comp _ (hl.sub (hl.comp ((s,0),u) he.contDiffAt)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem residual_root {s : ℝ} {h : X} {u : E} (hl : L ((s,h),u) = 0)
    (hf : f (pair s u) = T (L ((s,0),u))) : residual f L T ((s,h),u) = 0 := by
  simp only [residual,hl,hf,zero_sub,map_neg,add_neg_cancel]

end Curvature.Graph.Heights
